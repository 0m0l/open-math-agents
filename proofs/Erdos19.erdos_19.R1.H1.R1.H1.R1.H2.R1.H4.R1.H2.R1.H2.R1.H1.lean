import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1


/-!
Every inner line has two outer points. The inner triples form an edge labeling
of the six outer points, with each frame point labeling a matching. The table
lists the linear triple families up to permutations of the frame and outer
points. Each extension has a checked permutation to a table entry. When the
triples cover the outer points, the entry supplies seven disjoint color classes
and a cross-pair matching that leaves maximum degree five.
-/

namespace E19InnerPairs
open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Blocks := Finset Block

private def frame : Block := univ.filter (fun v => v.val < 5)
private def outer : Block := univ.filter (fun v => 6 ≤ v.val)
private def cone : Point := 5

private lemma frame_disjoint_outer : Disjoint frame outer := by decide
private lemma univ_partition : frame ∪ (insert cone outer) = univ := by decide

/-- Lines entirely on the four-point side and the cone point. -/
private def base : Blocks := insert frame (frame.image fun x => {cone, x})

/-- The cross pairs still available after inserting the inner lines. -/
private def cross (S : Blocks) : Finset (Point × Point) :=
  ((univ \ outer) ×ˢ outer).filter fun (x, y) =>
    ∀ a ∈ S, ¬ ({x, y} : Block) ⊆ a

private def crossPairs (R : Finset (Point × Point)) : Blocks :=
  R.image fun (x, y) => {x, y}

private def Fits (G : Finset (Point × Point)) (k : ℕ) : Prop :=
  (∀ x : Point, (G.filter fun p => p.1 = x).card ≤ k) ∧
  (∀ y : Point, (G.filter fun p => p.2 = y).card ≤ k)

private def Proper {k : ℕ} {S : Blocks} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private def InnerCases (p : Blocks → Prop) : Prop := ∀ S : Blocks,
    p S →
    (∀ a ∈ S, cone ∉ a ∧ 2 ≤ (a ∩ outer).card ∧ (a ∩ frame).card ≤ 1 ∧ a.card ≤ 5) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ S, x ∈ a ∧ y ∈ a) →
    4 ≤ (S.filter fun a => 3 ≤ a.card).card →
    (∀ x ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ x ∈ a) →
    (∑ a ∈ S, (a.card.choose 2 - 1)) ≤ 21 →
    ∃ R : Finset (Point × Point),
      R ⊆ cross S ∧ Fits R 1 ∧ Fits (cross S \ R) 5 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 7, Proper c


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

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

private def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

private inductive BTree where
  | leaf : List Nat → BTree
  | node : Nat → BTree → BTree → BTree

private def BTree.get? : BTree → Nat → Option Nat
  | .leaf data, i => data[i]?
  | .node n l r, i => if i < n then l.get? i else r.get? (i - n)

private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih

private def stance (i : Nat) : Nat := if i < 5 then 0 else if i = 5 then 1 else 2

private def respects (e : Fin 12 ≃ Fin 12) : Prop :=
  ∀ i, stance (e i).val = stance i.val

private theorem frame_iff (x : Fin 12) : x ∈ frame ↔ stance x.val = 0 := by
  fin_cases x <;> decide
private theorem outer_iff (x : Fin 12) : x ∈ outer ↔ stance x.val = 2 := by
  fin_cases x <;> decide
private theorem cone_iff (x : Fin 12) : x = cone ↔ stance x.val = 1 := by
  fin_cases x <;> decide

private theorem respects_frame {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x ∈ frame ↔ x ∈ frame := by simp only [frame_iff, he x]
private theorem respects_outer {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x ∈ outer ↔ x ∈ outer := by simp only [outer_iff, he x]
private theorem respects_cone {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x = cone ↔ x = cone := by simp only [cone_iff, he x]

private def pos (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

private def checkPerm (w : Nat) : Bool :=
  ((List.range 12).map (pos w)).all (fun x => x < 12) &&
  decide (((List.range 12).map (pos w)).Nodup) &&
  (List.range 12).all (fun i => stance (pos w i) == stance i)

private theorem perm_of_check {w : Nat} (hw : checkPerm w = true) :
    ∃ e : Fin 12 ≃ Fin 12, respects e ∧ ∀ i, (e i).val = pos w i.val := by
  simp only [checkPerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  let f : Fin 12 → Fin 12 := fun i =>
    ⟨pos w i.val, hw.1.1 _ (List.mem_map_of_mem (List.mem_range.mpr i.isLt))⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Fin.val hab
    exact (List.inj_on_of_nodup_map hw.1.2) (List.mem_range.mpr a.isLt)
      (List.mem_range.mpr b.isLt) h
  let e := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  exact ⟨e, fun i => hw.2 _ (List.mem_range.mpr i.isLt), fun _ => rfl⟩

private def moveMask (w m : Nat) : Nat :=
  (List.range 12).foldr (fun i acc => (if m.testBit i then 1 <<< pos w i else 0) ||| acc) 0

private theorem moveMask_bits (w m j : Nat) (is : List Nat) :
    ((is.foldr (fun i acc => (if m.testBit i then 1 <<< pos w i else 0) ||| acc) 0) : Nat).testBit j = true ↔
      ∃ i ∈ is, m.testBit i = true ∧ pos w i = j := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases hi : m.testBit i = true
    · simp only [hi, if_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      aesop
    · simp only [hi, if_false, Nat.zero_testBit, Bool.false_eq_true, false_or]
      aesop

private theorem moveMask_decode {w : Nat} {e : Fin 12 ≃ Fin 12}
    (he : ∀ i, (e i).val = pos w i.val) (m : Nat) :
    decode12 (moveMask w m) = (decode12 m).map e.toEmbedding := by
  ext x
  simp only [decode12, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    moveMask, moveMask_bits, List.mem_range]
  constructor
  · rintro ⟨i, hi, hb, hx⟩
    exact ⟨⟨i, hi⟩, hb, Fin.ext ((he _).trans hx)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, i.isLt, hi, (he i).symm⟩

private def tripleShape (m : Nat) : Bool :=
  (count12 (m &&& 31) == 1) && (count12 (m &&& 4032) == 2) && !(m.testBit 5)

private def candidates : List Nat := [193, 194, 196, 200, 208, 321, 322, 324, 328, 336, 385, 386, 388, 392, 400, 577, 578, 580, 584, 592, 641, 642, 644, 648, 656, 769, 770, 772, 776, 784, 1089, 1090, 1092, 1096, 1104, 1153, 1154, 1156, 1160, 1168, 1281, 1282, 1284, 1288, 1296, 1537, 1538, 1540, 1544, 1552, 2113, 2114, 2116, 2120, 2128, 2177, 2178, 2180, 2184, 2192, 2305, 2306, 2308, 2312, 2320, 2561, 2562, 2564, 2568, 2576, 3073, 3074, 3076, 3080, 3088]

private theorem frame_mask : encode12 frame = 31 := by decide +kernel
private theorem outer_mask : encode12 outer = 4032 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem mem_candidates {A : Finset (Fin 12)} (hf : (A ∩ frame).card = 1)
    (ho : (A ∩ outer).card = 2) (hc : cone ∉ A) : encode12 A ∈ candidates := by
  have h : (List.range 4096).all
      (fun m => !(tripleShape m) || candidates.contains m) = true := by decide +kernel
  have hm := List.all_eq_true.mp h (encode12 A) (List.mem_range.mpr (encode12_lt A))
  have ht : tripleShape (encode12 A) = true := by
    simp only [tripleShape, ← frame_mask, ← outer_mask, ← encode12_inter, count12_encode12,
      hf, ho, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', eq_self, true_and]
    exact Bool.eq_false_iff.mpr (fun h => hc ((testBit_encode12 A cone).mp h))
  simpa [ht, List.contains_iff_mem] using hm

private structure Row where
  blocks : List Nat
  colors : List (List Nat)
  exts : Nat

private def rowCands (blocks : List Nat) : List Nat :=
  candidates.filter (quickFits blocks)

private def rowsCount : Nat := 2297

private def pairMasks (is js : List Nat) : List Nat :=
  is.flatMap fun i => (js.filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def outerPairs : List Nat := pairMasks (List.range' 6 6) (List.range' 6 6)
private def crossMasks : List Nat := pairMasks (List.range 6) (List.range' 6 6)

private def freePair (blocks : List Nat) (p : Nat) : Bool :=
  blocks.all (fun b => (b &&& p) != p)

private def readFields (w n width : Nat) : List Nat :=
  (List.range n).map fun i => (w >>> (width * i)) &&& ((1 <<< width) - 1)

private def bitsOfRow (code : Nat) : Nat :=
  (code >>> 5) &&& ((1 <<< (7 * (code &&& 15))) - 1)

private def orderedPairs (lo hi : Nat) (crossOnly : Bool) : List Nat :=
  (List.range' 6 6).flatMap fun y =>
    ((List.range' lo hi).filter fun x => !crossOnly && x < y || crossOnly).map
      (fun x => (1 <<< x) ||| (1 <<< y))

private def decodeRow (code : Nat) : Row :=
  let n := code &&& 15
  let blocks := (readFields (bitsOfRow code) n 7).map fun i => candidates[i - 1]?.getD 0
  let rest := code >>> (5 + 7 * n)
  if code.testBit 4 then
    let R := ((orderedPairs 0 6 true).zipIdx).filterMap fun (p,i) =>
      if rest.testBit i then some p else none
    let all := [31,33,34,36,40,48] ++ blocks ++
      ((orderedPairs 6 6 false).filter (freePair blocks)) ++ R
    let colors := all.zip (readFields (rest >>> 36) all.length 3)
    let sets := (List.range 7).map fun c =>
      (colors.filterMap fun (m,c') => if c' == c then some m else none)
    ⟨blocks,sets,rest >>> (36 + 3 * all.length)⟩
  else ⟨blocks,[],rest⟩

private def BTree.row? (tree : BTree) (i : Nat) : Option Row :=
  (tree.get? i).map decodeRow

/-- A route stores twelve bits for the destination row and eleven
three-bit images for the frame and outer points. The cone is fixed. -/
private def routePerm (route : Nat) : Nat :=
  let digits := readFields (route >>> 12) 11 3
  let mapping := digits.take 5 ++ [5] ++ (digits.drop 5).map (· + 6)
  mapping.foldr (fun x w => x ||| (w <<< 4)) 0

private def checkOneExt (tree : BTree) (blocks : List Nat) (b route : Nat) : Bool :=
  let code := routePerm route
  let img := (b :: blocks).map (moveMask code)
  let dst := route &&& 4095
  if dst < rowsCount && checkPerm code then
    match tree.row? dst with
    | none => false
    | some row => img.all row.blocks.contains && row.blocks.all img.contains
  else false

private def checkExts (tree : BTree) (blocks : List Nat) : List Nat → Nat → Bool
  | [], _ => true
  | b :: bs, cs =>
    checkOneExt tree blocks b (cs &&& ((1 <<< 45) - 1)) && checkExts tree blocks bs (cs >>> 45)

private theorem checkExts_mem (tree : BTree) (blocks : List Nat) (bs : List Nat) (cs : Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ rank, checkOneExt tree blocks b rank = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [checkExts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨_, h.1⟩
    · exact ih _ h.2 hmem

private def absorbed (r : Row) : List Nat :=
  crossMasks.filter (fun p => r.colors.flatten.contains p)

private def missing (r : Row) : List Nat :=
  crossMasks.filter (fun p => freePair r.blocks p && !r.colors.flatten.contains p)

private def pairwiseDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, acc => (m &&& acc) == 0 && pairwiseDisjoint ms (m ||| acc)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : pairwiseDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hs.2⟩⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hm
      · exact h.1
      · exact (hsplit n hm).2
    · intro n hn
      rw [Nat.and_comm]
      exact (hsplit n hn).1

private def checkColor (r : Row) : Bool :=
  (r.colors.length == 7) &&
  r.colors.all (fun ms => pairwiseDisjoint ms 0) &&
  (([31, 33, 34, 36, 40, 48] ++ r.blocks) ++ outerPairs.filter (freePair r.blocks)).all
    r.colors.flatten.contains &&
  (List.range 12).all (fun i => ((absorbed r).filter (fun m => m.testBit i)).length ≤ 1) &&
  (List.range 12).all (fun i => ((missing r).filter (fun m => m.testBit i)).length ≤ 5)

private def supportMask (blocks : List Nat) : Nat := blocks.foldr (· ||| ·) 0

private def checkRow (tree : BTree) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 4096) &&
  (if (supportMask r.blocks &&& 4032) == 4032 && 4 ≤ r.blocks.length then
    checkColor r else true) &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

private def checkIdx (tree : BTree) (idx : Nat) : Bool :=
  match tree.row? idx with
  | none => false
  | some r => checkRow tree r

private def checkRange (tree : BTree) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

private theorem checkRange_mem {tree : BTree} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases eq : idx = start
    · subst eq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private theorem checkRange_add {tree : BTree} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

private theorem row_checks {tree : BTree} {idx : Nat} {r : Row}
    (h : checkIdx tree idx = true) (hr : tree.row? idx = some r) :
    (∀ m ∈ r.blocks, m < 4096) ∧
    ((supportMask r.blocks &&& 4032) = 4032 → 4 ≤ r.blocks.length → checkColor r = true) ∧
    checkExts tree r.blocks (rowCands r.blocks) r.exts = true := by
  simp only [checkIdx, hr, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, h.2⟩
  intro hm hn
  simpa [hm, hn] using h.1.2

private theorem state_cons (m : Nat) (ms : List Nat) :
    stateOf12 (m :: ms) = insert (decode12 m) (stateOf12 ms) := by
  simp [stateOf12, List.toFinset_cons, image_insert]

private theorem state_map (w : Nat) (e : Fin 12 ≃ Fin 12)
    (he : ∀ x, (e x).val = pos w x.val) (ms : List Nat) :
    stateOf12 (ms.map (moveMask w)) = (stateOf12 ms).image (Finset.map e.toEmbedding) := by
  induction ms with
  | nil => simp [stateOf12]
  | cons m ms ih => simp only [List.map_cons, state_cons, moveMask_decode he, image_insert, ih]

private theorem step {tree : BTree} {idx : Nat} {row : Row}
    (hall : ∀ i < rowsCount, checkIdx tree i = true)
    (hi : idx < rowsCount) (hr : tree.row? idx = some row)
    (A : Finset (Fin 12)) (hf : (A ∩ frame).card = 1) (ho : (A ∩ outer).card = 2)
    (hc : cone ∉ A) (hfit : ∀ B ∈ stateOf12 row.blocks, (A ∩ B).card ≤ 1) :
    ∃ j < rowsCount, ∃ dst, tree.row? j = some dst ∧
      ∃ e : Fin 12 ≃ Fin 12, respects e ∧
        stateOf12 dst.blocks = (insert A (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  obtain ⟨hb, _, hs⟩ := row_checks (hall idx hi) hr
  have hmem : encode12 A ∈ rowCands row.blocks := by
    refine List.mem_filter.mpr ⟨mem_candidates hf ho hc, List.all_eq_true.mpr ?_⟩
    intro m hm
    rw [clearBit_zero_iff, ← encode12_decode12 (hb m hm), ← encode12_inter, count12_encode12, inter_comm]
    exact hfit _ (mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩)
  obtain ⟨rank, hcode⟩ := checkExts_mem _ _ _ _ hs _ hmem
  let code := routePerm rank
  let img := (encode12 A :: row.blocks).map (moveMask code)
  let k := rank &&& 4095
  change (if k < rowsCount && checkPerm code then
      match tree.row? k with
      | none => false
      | some dst => img.all dst.blocks.contains && dst.blocks.all img.contains
    else false) = true at hcode
  split at hcode
  · rename_i ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    cases hd : tree.row? k with
    | none => simp [hd] at hcode
    | some dst =>
      simp only [hd, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
      obtain ⟨e, he, hepos⟩ := perm_of_check ht.2
      refine ⟨k, ht.1, dst, hd, e, he, ?_⟩
      have hmem : dst.blocks.toFinset = img.toFinset := by
        ext x
        simp only [List.mem_toFinset]
        exact ⟨hcode.2 x, hcode.1 x⟩
      have hstate := congrArg (fun ms : Finset Nat => ms.image decode12) hmem
      change stateOf12 dst.blocks = stateOf12 img at hstate
      rw [hstate]
      dsimp only [img]
      rw [state_map code e hepos, state_cons, decode12_encode12]
  · contradiction

private theorem map_keep_inter {e : Fin 12 ≃ Fin 12} {D : Finset (Fin 12)}
    (hD : ∀ x, e x ∈ D ↔ x ∈ D) (A : Finset (Fin 12)) :
    A.map e.toEmbedding ∩ D = (A ∩ D).map e.toEmbedding := by
  ext x
  simp only [mem_inter, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    exact ⟨a, ⟨ha, (hD a).mp hd⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (hD a).mpr hd⟩

private theorem map_twice (e f : Fin 12 ≃ Fin 12) (A : Finset (Fin 12)) :
    (A.map e.toEmbedding).map f.toEmbedding = A.map (e.trans f).toEmbedding := by
  ext x
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨e a, ⟨a, ha, rfl⟩, h⟩

private theorem reach {tree : BTree} {root : Row}
    (hz : tree.row? 0 = some root) (hroot : root.blocks = [])
    (hall : ∀ i < rowsCount, checkIdx tree i = true)
    (J : Finset (Finset (Fin 12)))
    (hshape : ∀ A ∈ J, (A ∩ frame).card = 1 ∧ (A ∩ outer).card = 2 ∧ cone ∉ A)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ j < rowsCount, ∃ dst, tree.row? j = some dst ∧
      ∃ e : Fin 12 ≃ Fin 12, respects e ∧
        stateOf12 dst.blocks = J.image (Finset.map e.toEmbedding) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, by decide, root, hz, Equiv.refl _, fun _ => rfl, by simp [hroot, stateOf12]⟩
  | @insert A J ha ih =>
    obtain ⟨j, hj, row, hr, e, he, hstate⟩ :=
      ih (fun B hB => hshape B (mem_insert_of_mem hB))
        (fun B hB C hC => hlin B (mem_insert_of_mem hB) C (mem_insert_of_mem hC))
    obtain ⟨hf, ho, hc⟩ := hshape A (mem_insert_self _ _)
    let B := A.map e.toEmbedding
    have hf' : (B ∩ frame).card = 1 := by
      dsimp only [B]
      rw [map_keep_inter (respects_frame he), card_map, hf]
    have ho' : (B ∩ outer).card = 2 := by
      dsimp only [B]
      rw [map_keep_inter (respects_outer he), card_map, ho]
    have hc' : cone ∉ B := by
      intro hx
      obtain ⟨x, hx, heq⟩ := mem_map.mp hx
      exact hc ((respects_cone he x).mp heq ▸ hx)
    have hfit : ∀ C ∈ stateOf12 row.blocks, (B ∩ C).card ≤ 1 := by
      intro C hC
      rw [hstate] at hC
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
      dsimp only [B]
      rw [← map_inter, card_map]
      exact hlin A (mem_insert_self _ _) D (mem_insert_of_mem hD) (fun eq => ha (eq.symm ▸ hD))
    obtain ⟨k, hk, dst, hd, f, hfp, hdst⟩ := step hall hj hr B hf' ho' hc' hfit
    refine ⟨k, hk, dst, hd, e.trans f, fun x => (hfp (e x)).trans (he x), ?_⟩
    rw [hdst, hstate, image_insert, image_image, image_insert]
    have hcomp : map f.toEmbedding ∘ map e.toEmbedding = map (e.trans f).toEmbedding :=
      funext (map_twice e f)
    rw [hcomp]
    simp only [B, map_twice]

private theorem supportMask_bit (ms : List Nat) (i : Nat) :
    (supportMask ms).testBit i = true ↔ ∃ m ∈ ms, m.testBit i = true := by
  induction ms with
  | nil => simp [supportMask]
  | cons x xs ih =>
    change (x ||| supportMask xs).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    aesop

private theorem mask_free {row : Row} (hb : ∀ m ∈ row.blocks, m < 4096)
    (P : Finset (Fin 12)) :
    freePair row.blocks (encode12 P) = true ↔
      ∀ A ∈ stateOf12 row.blocks, ¬ P ⊆ A := by
  simp only [freePair, List.all_eq_true, bne_iff_ne]
  constructor
  · intro h A hA hs
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
    have hm' := List.mem_toFinset.mp hm
    have he := h m hm'
    rw [Nat.and_comm, ← encode12_decode12 (hb m hm'), ← encode12_inter, inter_eq_left.mpr hs] at he
    exact he rfl
  · intro h m hm he
    rw [Nat.and_comm, ← encode12_decode12 (hb m hm), ← encode12_inter] at he
    exact h _ (mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩)
      (inter_eq_left.mp (encode12_injective he))

private theorem cross_mem {S : Finset (Finset (Fin 12))} {p : Fin 12 × Fin 12} :
    p ∈ cross S ↔ p.1 ∉ outer ∧ p.2 ∈ outer ∧ ∀ A ∈ S, ¬ ({p.1, p.2} : Finset _) ⊆ A := by
  rcases p with ⟨x,y⟩
  simp [cross, and_assoc]

private theorem mem_pairMasks {xs ys : List Nat} {x y : Fin 12}
    (hx : x.val ∈ xs) (hy : y.val ∈ ys) (hxy : x.val < y.val) :
    encode12 {x,y} ∈ pairMasks xs ys := by
  rw [encode12_pair x y (fun h => (Nat.ne_of_lt hxy) (congrArg Fin.val h))]
  refine List.mem_flatMap.mpr ⟨_, hx, ?_⟩
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hy, decide_eq_true hxy⟩, by simp [Nat.shiftLeft_eq]⟩

private theorem cross_mask {p : Fin 12 × Fin 12} (hx : p.1 ∉ outer) (hy : p.2 ∈ outer) :
    encode12 {p.1,p.2} ∈ crossMasks := by
  have hx' : p.1.val < 6 := by
    simp [outer] at hx
    omega
  have hy' : 6 ≤ p.2.val := by simpa [outer] using hy
  exact mem_pairMasks (List.mem_range.mpr hx')
    (List.mem_range'_1.mpr ⟨hy', by have := p.2.isLt; omega⟩) (by omega)

private theorem outer_pair_mask {x y : Fin 12} (hx : x ∈ outer) (hy : y ∈ outer) (hxy : x < y) :
    encode12 {x,y} ∈ outerPairs := by
  have hx' : 6 ≤ x.val := by simpa [outer] using hx
  have hy' : 6 ≤ y.val := by simpa [outer] using hy
  exact mem_pairMasks
    (List.mem_range'_1.mpr ⟨hx', by have := x.isLt; omega⟩)
    (List.mem_range'_1.mpr ⟨hy', by have := y.isLt; omega⟩) hxy

private theorem pair_encode_inj_on {S : Finset (Finset (Fin 12))} :
    Set.InjOn (fun p : Fin 12 × Fin 12 => encode12 {p.1,p.2}) (↑(cross S) : Set _) := by
  intro p hp q hq he
  have hh := encode12_injective he
  have hp1 := (cross_mem.mp hp).1
  have hp2 := (cross_mem.mp hp).2.1
  have hq1 := (cross_mem.mp hq).1
  have hq2 := (cross_mem.mp hq).2.1
  have h1 : p.1 ∈ ({q.1,q.2} : Finset _) := hh ▸ mem_insert_self _ _
  have h2 : p.2 ∈ ({q.1,q.2} : Finset _) := hh ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2
  exact Prod.ext (h1.resolve_right (fun h => hp1 (h.symm ▸ hq2)))
    (h2.resolve_left (fun h => hq1 (h ▸ hp2)))

private theorem verifyDegree {S : Finset (Finset (Fin 12))}
    {G : Finset (Fin 12 × Fin 12)} (hG : G ⊆ cross S) (ms : List Nat) (k : ℕ)
    (hmask : ∀ p ∈ G, encode12 {p.1,p.2} ∈ ms)
    (hdeg : ∀ i ∈ List.range 12, (ms.filter (fun m => m.testBit i)).length ≤ k) :
    Fits G k := by
  let mask : Fin 12 × Fin 12 → Nat := fun p => encode12 {p.1,p.2}
  have count (f : (Fin 12 × Fin 12) → Fin 12)
      (hf : ∀ p, f p ∈ ({p.1,p.2} : Finset _)) (x : Fin 12) :
      (G.filter fun p => f p = x).card ≤ k := by
    let K := G.filter fun p => f p = x
    have hsub : K.image mask ⊆ (ms.filter (fun m => m.testBit x.val)).toFinset := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      obtain ⟨hpG, rfl⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmask p hpG, (testBit_encode12 _ _).mpr (hf p)⟩)
    have hcard : (K.image mask).card = K.card :=
      card_image_of_injOn (fun p hp q hq => pair_encode_inj_on
        (hG (mem_filter.mp hp).1) (hG (mem_filter.mp hq).1))
    rw [← hcard]
    exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (hdeg _ (List.mem_range.mpr x.isLt)))
  exact ⟨count Prod.fst (fun _ => mem_insert_self _ _),
    count Prod.snd (fun _ => mem_insert_of_mem (mem_singleton_self _))⟩

private theorem color_sound {row : Row} (hl : row.colors.length = 7)
    (hs : ∀ ms ∈ row.colors, pairwiseDisjoint ms 0 = true) :
    ∃ c : Finset (Fin 12) → Fin 7, ∀ A B,
      encode12 A ∈ row.colors.flatten → encode12 B ∈ row.colors.flatten →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  have hex (A : Finset (Fin 12)) (hA : encode12 A ∈ row.colors.flatten) :
      ∃ k : Fin 7, encode12 A ∈ row.colors[k.val]'(hl.symm ▸ k.isLt) := by
    obtain ⟨ms, hm, hA'⟩ := List.mem_flatten.mp hA
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hl ▸ hj⟩, hA'⟩
  let c (A : Finset (Fin 12)) : Fin 7 :=
    if h : encode12 A ∈ row.colors.flatten then (hex A h).choose else 0
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet he
  have hAm := (hex A hA).choose_spec
  have hBm := (hex B hB).choose_spec
  simp only [c, dif_pos hA, dif_pos hB] at he
  rw [← he] at hBm
  let k := (hex A hA).choose
  have hk : k.val < row.colors.length := hl.symm ▸ k.isLt
  have hpair : (row.colors[k.val]'hk).Pairwise (fun a b => a &&& b = 0) :=
    (disjoint_of_check _ 0 (hs _ (List.getElem_mem hk))).2
  let : Std.Symm (fun a b : Nat => a &&& b = 0) := ⟨fun a b h => by rwa [Nat.and_comm]⟩
  exact (inter12_nonzero_iff A B).mpr hmeet
    (hpair.forall hAm hBm (fun eq => hne (encode12_injective eq)))

private theorem inner_partition (A : Finset (Fin 12)) (hc : cone ∉ A) :
    (A ∩ frame) ∪ (A ∩ outer) = A := by
  ext x
  have hx : x ∈ frame ∨ x = cone ∨ x ∈ outer := by
    have hx' : x ∈ frame ∪ insert cone outer := by rw [univ_partition]; exact mem_univ _
    simpa only [mem_union, mem_insert] using hx'
  simp only [mem_union, mem_inter]
  rcases hx with hf | rfl | ho <;> tauto

private theorem inner_card (A : Finset (Fin 12)) (hc : cone ∉ A) :
    A.card = (A ∩ frame).card + (A ∩ outer).card := by
  rw [← card_union_of_disjoint (frame_disjoint_outer.mono inter_subset_right inter_subset_right),
    inner_partition A hc]

private theorem inner_cross {S : Finset (Finset (Fin 12))}
    (hs : ∀ A ∈ S, cone ∉ A ∧ (A ∩ outer).card = 2) :
    cross S = cross (S.filter (fun A => 3 ≤ A.card)) := by
  ext p
  simp only [cross_mem]
  refine ⟨fun ⟨hx,hy,h⟩ => ⟨hx,hy,fun A hA => h A (mem_filter.mp hA).1⟩, ?_⟩
  rintro ⟨hx,hy,h⟩
  refine ⟨hx,hy,fun A hA hsub => ?_⟩
  by_cases h3 : 3 ≤ A.card
  · exact h A (mem_filter.mpr ⟨hA,h3⟩) hsub
  · have ho := (hs A hA).2
    have eq := eq_of_subset_of_card_le (inter_subset_left : A ∩ outer ⊆ A) (by omega)
    exact hx (mem_inter.mp (eq.symm ▸ hsub (mem_insert_self _ _))).2

private theorem base_covered (A : Finset (Fin 12)) (hA : A ∈ base) :
    encode12 A ∈ ([31,33,34,36,40,48] : List Nat) := by
  rcases mem_insert.mp hA with rfl | hA
  · simp [frame_mask]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    fin_cases x <;> simp [frame] at hx
    all_goals decide +kernel

private theorem terminal {S : Finset (Finset (Fin 12))} {row : Row}
    (hstate : stateOf12 row.blocks = S.filter (fun A => 3 ≤ A.card))
    (hs : ∀ A ∈ S, cone ∉ A ∧ (A ∩ outer).card = 2)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hb : ∀ m ∈ row.blocks, m < 4096) (hcheck : checkColor row = true) :
    ∃ R, R ⊆ cross S ∧ Fits R 1 ∧ Fits (cross S \ R) 5 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 7, Proper c := by
  simp only [checkColor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hlen,hdisj⟩,hcover⟩,hmatch⟩,hdeg⟩ := hcheck
  let R := (cross S).filter (fun p => row.colors.flatten.contains (encode12 {p.1,p.2}))
  have hcross : cross S = cross (stateOf12 row.blocks) := by rw [hstate]; exact inner_cross hs
  have hR : Fits R 1 := by
    refine verifyDegree (filter_subset _ _) (absorbed row) 1 ?_ hmatch
    intro p hp
    obtain ⟨hpc,hpR⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := cross_mem.mp hpc
    exact List.mem_filter.mpr ⟨cross_mask hx hy,hpR⟩
  have hG : Fits (cross S \ R) 5 := by
    refine verifyDegree sdiff_subset (missing row) 5 ?_ hdeg
    intro p hp
    obtain ⟨hpc,hpR⟩ := mem_sdiff.mp hp
    have hnc : row.colors.flatten.contains (encode12 {p.1,p.2}) = false :=
      Bool.eq_false_iff.mpr (fun h => hpR (mem_filter.mpr ⟨hpc,h⟩))
    rw [hcross] at hpc
    obtain ⟨hx,hy,hfree⟩ := cross_mem.mp hpc
    exact List.mem_filter.mpr ⟨cross_mask hx hy, by rw [(mask_free hb _).mpr hfree, hnc]; rfl⟩
  refine ⟨R, filter_subset _ _, hR, hG, ?_⟩
  obtain ⟨c,hc⟩ := color_sound hlen hdisj
  have hcases (A : Finset (Fin 12)) (hA : A ∈ base ∪ S ∪ crossPairs R) :
      encode12 A ∈ row.colors.flatten := by
    rcases mem_union.mp hA with hA | hA
    · apply hcover
      rcases mem_union.mp hA with hA | hA
      · exact List.mem_append_left _ (List.mem_append_left _ (base_covered A hA))
      · by_cases h3 : 3 ≤ A.card
        · have h : A ∈ stateOf12 row.blocks := hstate.symm ▸ mem_filter.mpr ⟨hA,h3⟩
          obtain ⟨m, hm, rfl⟩ := mem_image.mp h
          have hm' := List.mem_toFinset.mp hm
          rw [encode12_decode12 (hb m hm')]
          exact List.mem_append_left _ (List.mem_append_right _ hm')
        · have ho := (hs A hA).2
          have heq := eq_of_subset_of_card_le (inter_subset_left : A ∩ outer ⊆ A) (by omega)
          have hcardA : A.card = 2 := heq ▸ ho
          obtain ⟨x,y,hxy,hAxy⟩ := (pair12_mask_iff A).mp hcardA
          have hAp : A = {x,y} := encode12_injective
            (hAxy.trans (encode12_pair x y (ne_of_lt hxy)).symm)
          subst A
          have hmem : ({x,y} : Finset (Fin 12)) ⊆ outer := fun z hz => (mem_inter.mp (heq.symm ▸ hz)).2
          have hor := outer_pair_mask (hmem (mem_insert_self _ _)) (hmem (mem_insert_of_mem (mem_singleton_self _))) hxy
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨hor, (mask_free hb {x,y}).mpr ?_⟩)
          intro B hB hsub
          rw [hstate] at hB
          obtain ⟨hBS,hB3⟩ := mem_filter.mp hB
          have hh := hlin {x,y} hA B hBS (by intro eq; rw [← eq] at hB3; omega)
          rw [inter_eq_left.mpr hsub] at hh
          omega
    · obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hA
      -- Absorbed pairs already occur in the color table.
      exact (List.contains_iff_mem.mp (mem_filter.mp hp).2)
  refine ⟨fun A => c A.val, ?_⟩
  intro A B hne hmeet
  exact hc _ _ (hcases _ A.property) (hcases _ B.property) (fun h => hne (Subtype.ext h)) hmeet

private theorem mem_map_equiv {e : Fin 12 ≃ Fin 12} {A : Finset (Fin 12)} {x : Fin 12} :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A :=
  ⟨fun h => by obtain ⟨y,hy,eq⟩ := mem_map.mp h; exact (e.injective eq ▸ hy),
    fun h => mem_map.mpr ⟨x,h,rfl⟩⟩

private theorem cross_transport {e : Fin 12 ≃ Fin 12} (he : respects e)
    (S : Finset (Finset (Fin 12))) (p : Fin 12 × Fin 12) :
    (e p.1, e p.2) ∈ cross (S.image (map e.toEmbedding)) ↔ p ∈ cross S := by
  simp only [cross_mem, respects_outer he, mem_image, insert_subset_iff, singleton_subset_iff]
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,fun A hA hmem => ?_⟩
    exact h _ ⟨A,hA,rfl⟩ ⟨mem_map_equiv.mpr hmem.1,mem_map_equiv.mpr hmem.2⟩
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,fun B hB hmem => ?_⟩
    obtain ⟨A,hA,rfl⟩ := hB
    exact h _ hA ⟨mem_map_equiv.mp hmem.1,mem_map_equiv.mp hmem.2⟩

private theorem base_transport {e : Fin 12 ≃ Fin 12} (he : respects e)
    {A : Finset (Fin 12)} (hA : A ∈ base) : A.map e.toEmbedding ∈ base := by
  rcases mem_insert.mp hA with rfl | hA
  · have h : frame.map e.toEmbedding = frame := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [mem_map_equiv, respects_frame he]
    rw [h]; exact mem_insert_self _ _
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    have hc := (respects_cone he cone).mpr rfl
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨e x, (respects_frame he x).mpr hx, ?_⟩
    simp [hc]

private theorem pullback {e : Fin 12 ≃ Fin 12} (he : respects e)
    (S : Finset (Finset (Fin 12)))
    (h : let S' := S.image (map e.toEmbedding)
      ∃ R, R ⊆ cross S' ∧ Fits R 1 ∧ Fits (cross S' \ R) 5 ∧
        ∃ c : ↑(base ∪ S' ∪ crossPairs R) → Fin 7, Proper c) :
    ∃ R, R ⊆ cross S ∧ Fits R 1 ∧ Fits (cross S \ R) 5 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 7, Proper c := by
  let S' := S.image (map e.toEmbedding)
  obtain ⟨R',hsub,hmatch,hfit,c,hc⟩ := h
  let F := Equiv.prodCongr e e
  let R := (cross S).filter fun p => F p ∈ R'
  have hmove (p : Fin 12 × Fin 12) (hp : p ∈ cross S \ R) : F p ∈ cross S' \ R' := by
    obtain ⟨hpc,hpr⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(cross_transport he S p).mpr hpc,
      fun hh => hpr (mem_filter.mpr ⟨hpc,hh⟩)⟩
  have hbound {G G' : Finset (Fin 12 × Fin 12)} {k : ℕ}
      (hm : ∀ p ∈ G, F p ∈ G')
      (f : Fin 12 × Fin 12 → Fin 12) (hf : ∀ p, f (F p) = e (f p))
      (h : ∀ x, (G'.filter (fun p => f p = x)).card ≤ k) (x : Fin 12) :
      (G.filter (fun p => f p = x)).card ≤ k := by
    let K := G.filter (fun p => f p = x)
    have hsub' : K.image F ⊆ G'.filter (fun p => f p = e x) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm p hp', (hf p).trans (congrArg e heq)⟩
    change K.card ≤ k
    rw [← card_image_of_injective _ F.injective]
    exact (card_le_card hsub').trans (h _)
  have hR (p : Fin 12 × Fin 12) (hp : p ∈ R) : F p ∈ R' := (mem_filter.mp hp).2
  refine ⟨R,filter_subset _ _,
    ⟨hbound hR Prod.fst (fun _ => rfl) hmatch.1,hbound hR Prod.snd (fun _ => rfl) hmatch.2⟩,
    ⟨hbound hmove Prod.fst (fun _ => rfl) hfit.1,hbound hmove Prod.snd (fun _ => rfl) hfit.2⟩,?_⟩
  have hmem (A : Finset (Fin 12)) (hA : A ∈ base ∪ S ∪ crossPairs R) :
      A.map e.toEmbedding ∈ base ∪ S' ∪ crossPairs R' := by
    rcases mem_union.mp hA with hA | hA
    · rcases mem_union.mp hA with hA | hA
      · exact mem_union_left _ (mem_union_left _ (base_transport he hA))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hA))
    · obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hA
      have hpr : (e x,e y) ∈ R' := (mem_filter.mp hp).2
      exact mem_union_right _ (mem_image.mpr ⟨(e x,e y),hpr,by simp⟩)
  refine ⟨fun A => c ⟨A.val.map e.toEmbedding,hmem _ A.property⟩,?_⟩
  intro A B hne hmeet
  apply hc
  · intro h
    exact hne (Subtype.ext (map_injective _ (Subtype.mk.inj h)))
  · rw [← map_inter]
    exact hmeet.map

private theorem support_checked {r : Row} {J : Finset (Finset (Fin 12))}
    (hJ : stateOf12 r.blocks = J) (hs : ∀ x ∈ outer, ∃ A ∈ J, x ∈ A) :
    supportMask r.blocks &&& 4032 = 4032 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : (4032 : Nat).testBit i = true
  · have hi : i < 12 := by
      by_contra! hn
      have hfalse := Nat.testBit_lt_two_pow (show 4032 < 2 ^ i from
        (by decide : 4032 < 2 ^ 12).trans_le (Nat.pow_le_pow_right (by decide) hn))
      rw [hfalse] at h
      contradiction
    let x : Fin 12 := ⟨i,hi⟩
    have hx : x ∈ outer := (testBit_encode12 outer x).mp (by rw [outer_mask]; exact h)
    obtain ⟨A,hA,hxA⟩ := hs x hx
    rw [← hJ] at hA
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
    have hmx : m.testBit i = true := (mem_filter.mp hxA).2
    rw [h, Bool.and_true]
    exact (supportMask_bit r.blocks i).mpr ⟨m,List.mem_toFinset.mp hm,hmx⟩
  · simp [Bool.eq_false_iff.mpr h]

private theorem solve {tree : BTree} {root : Row}
    (hz : tree.row? 0 = some root) (hroot : root.blocks = [])
    (hall : ∀ i < rowsCount, checkIdx tree i = true) :
    InnerCases (fun S => ∀ a ∈ S, (a ∩ outer).card = 2) := by
  classical
  intro S hp hsize hlin _ hn hsup _
  let J := S.filter (fun a => 3 ≤ a.card)
  have hshape : ∀ A ∈ J, (A ∩ frame).card = 1 ∧ (A ∩ outer).card = 2 ∧ cone ∉ A := by
    intro A hA
    obtain ⟨ha,h3⟩ := mem_filter.mp hA
    obtain ⟨hno,_,hf,_⟩ := hsize A ha
    have ho := hp A ha
    have hc := inner_card A hno
    exact ⟨by omega,ho,hno⟩
  obtain ⟨i,hi,r,hr,e,he,hJ⟩ := reach hz hroot hall J hshape
    (fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
  apply pullback he S
  let S' := S.image (map e.toEmbedding)
  have hstate : stateOf12 r.blocks = S'.filter (fun A => 3 ≤ A.card) := by
    rw [hJ]
    ext A
    simp only [J,S',mem_image,mem_filter]
    constructor
    · rintro ⟨B,⟨hb,h3⟩,rfl⟩
      exact ⟨⟨B,hb,rfl⟩, by simpa using h3⟩
    · rintro ⟨⟨B,hb,rfl⟩,h3⟩
      exact ⟨B,⟨hb, by simpa using h3⟩,rfl⟩
  have hsize' : ∀ A ∈ S', cone ∉ A ∧ (A ∩ outer).card = 2 := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    refine ⟨fun hm => ?_, by rw [map_keep_inter (respects_outer he),card_map,hp B hB]⟩
    obtain ⟨x,hx,hxc⟩ := mem_map.mp hm
    exact (hsize B hB).1 ((respects_cone he x).mp hxc ▸ hx)
  have hlin' : ∀ A ∈ S', ∀ B ∈ S', A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    rw [← map_inter,card_map]
    exact hlin U hU V hV (fun eq => hne (congrArg _ eq))
  have hsup' : ∀ x ∈ outer, ∃ A ∈ J.image (map e.toEmbedding), x ∈ A := by
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨A,hA,h3,hy⟩ := hsup y ((respects_outer he y).mp hx)
    exact ⟨A.map e.toEmbedding,mem_image_of_mem _ (mem_filter.mpr ⟨hA,h3⟩),mem_map_equiv.mpr hy⟩
  obtain ⟨hb,hcol,_⟩ := row_checks (hall i hi) hr
  have hn' : 4 ≤ r.blocks.length := by
    have hh : J.card = (stateOf12 r.blocks).card := by
      rw [hJ,card_image_of_injective _ (map_injective _)]
    change 4 ≤ J.card at hn
    rw [hh] at hn
    exact hn.trans ((card_image_le).trans (List.toFinset_card_le _))
  exact terminal hstate hsize' hlin' hb (hcol (support_checked hJ hsup') hn')

set_option maxRecDepth 4096 in
private def certLLLLLLL : BTree :=
  .leaf [
    0x22c6a34400091634e2200048b1a6a10002458d346000122c69a220009a2351a20004d11a7110002688d350800134469a300009a234d110004d81a8d100026c0d388800136069a840009b034d180004d81a68880026c61468800136309c440009b184d420004d8c268c00026c613444001363423440009b1a0e220004d8d06a100026c68346000136341a22000d22351a20006911a7110003488d3508001a4469a30000d2234d110006981a8d100034c0d3888001a6069a84000d3034d180006981a68880034c614688001a6309c44000d3184d42000698c268c00034c613444001a6342344000d31a0e22000698d06a100034c683460001a6341a22000d84351a20006c21a7110003610d3508001b0869a30000d8434d110006c2c28d1000361613888001b0b09a84000d8584d180006c2c2688800361684688001b0b41c44000d85a0d420006c2d068c000361683444001b190a344000d8c84e220006c6426a1000363213460001b1909a22000d8ca11a20006c650711000363283508001b1941a30000d8ca0d110006c6888d1000363443888001b1a21a84000d8d10d180006c68868880020,
    0x1ab088d10008d58438880036ac21a84001b5610d18000dab086888006ea84468800475421c44001baa10d42000dd50868c0006ea843444003762223440023b110e22000dd8886a10006ec44346000376221a22001ab182e22000958c16a10004ac60b46000256305a220012b190e22000958c86a10004ac64346000256321a2200156a111a20012b50871100075a843508003ad421a30001d6a10d11000eb8888d100095c443888003ae221a84001d7110d18000eb88868880075460b888002aa305a8400155182d18000aa8c1688800554643888002aa321a8400155190d18000aa8c8688800563444688004b1a21c44001d8d10d42000ec68868c000763443444003b1305c4400158982d42000ac4c168c00056260b444002b1321c4400158990d42000ac4c868c000562643444002b1a05c4400158d02d42000ac68168c00056340b444002b1a21c4400158d10d42000ac68868c0005634434440020a1,
    0x23a508d100151d44388800a8ea21a84004c7510d1800263a8868880132b28468800a95a21c440054ad10d420026568868c00132b44344400976141c440043b0a09c2001dd8504cc000eec282644007762223440043b110d42001dd88868c000eec44344400776221a840033b110d180019d888688800d6328468800ab1a21c4400558d10d420026c68868c001363443444009ae141c44004570a09c2001eb8504cc000f5c282644007ae22234400457110d42001eb88868c000f5c443444007ae221a8400357110d18001ab888688800d63283888008b1941384003d8ca0998001ec6504c8800f63444688008b1a21a84003d8d10d18001ec688688800f63443508006b1a21a3000358d10d11001ac6886a1000b63443460005b1a21a220028a082,
    0xb086a34400658d10e220032c6886a100176344346000bb1a21a220059a146e22002950635190012a831a8580095418d4218049a846e22002952235190012a911a8580095488d4218049b1851a2002958c18990012ac60c458009563062218049b1a11a2002958c88990012ac64445800956322221804d2146e22002aa06351900135031a858009a818d421804d2846e22002aa22351900135111a858009a888d421804d31851a2002aa8c189900135460c458009aa306221804d31a11a2002aa8c8899001354644458009aa322221804d85851a2001ec2c28ca000f61614642007b0b42344003d85a1194001ec2d08c8400f63214688007b190a328003d8c85190801ec6508d1000f63284650007b19423210039e082,
    0xb1a22344006b56111a20031ab088990018d584445800c6ac222218062a0c71a2002950638990014a831c45800a5418e2218052a4471a2002952238990014a911c45800a5488e2218052b1831a2002958c18990014ac60c45800a563062218052b1911a2002958c88990014ac64445800a56322221805540c71a2002aa06389900155031c45800aa818e221805544471a2002aa22389900155111c45800aa888e221805551831a2002aa8c189900155460c45800aaa306221805551911a2002aa8c889900155464445800aaa322221805585851a20022c2c2899001161614458008b0b0a221804585a11a20022c2d0899001161684458008b0b4222180458c851a20022c642899001163214458008b190a22180458ca11a20022c650899001163284458008b19422218041e0a2,
    0x8e90a34400dc74a0e22006e3a886a100371d44346001a8ea21a2200d4ac851a2006e565071100372b44350801b95a21a3000d4ad10d110069d8116a1001eec08a2e000e760451620073b102e22003dd8814cc001cec40a64400e76222344007bb110d180039d888688801d6321468801bb1941c4400dd8d10d42006ec68868c00356344344401aae045a84007d70228b8003ab811458801d5c40b88800fae20533000757102991003ab8888d1001f5c44346000eae221a2200758c22d42003ec61145c001d6308a2c400eb1a05c44007d8d02998003ac6814c8801d6344468800fb1a21a3000758d10d110038789063,
    0xb0b4234401058ca0e220082c6886a100416344346001fb1a21a2200fca530a32005652d04e1002b296816a001494b40b4200a4a8b1132005656506a1002b2b2832a00149594194200a4a9911a200565688711002b2b44346001495a21a2200a4ad10d18004e56886888027614c28c8015b0b4138400ad85a05a80052c2d02d08029622c44c8015b1941a8400ad8ca0ca80052c650650802962644688015b1a21c4400ad8d10d180052c688688802963443460013b1a21a22009d88b0d42003ec458463001d622c230300eb1321c44007d8990a16003ac4c8508601d6344468800fb1a2222c00758d11110c038a09063,
    0x2c4c18d1004b63443888025b1a21a8401158d10d180086c68868880432a60b8880199530538400bca982998005a54c14c8802d2b44468801995a21a8400bcad10d18005a5688688802cab80b8880157540542c00a3aa02a10c05158c88d1002aec4444580147622222180a58982e220066c4c14e1002f6260a660016b130532200b58d111a20066c6886a1002f63443460016b1a21a2200b54e02e220056b50150b00295a80a843014aa32234400ad71111160052b888888602963443508011b1a21a3000858d10d110042c4c870a001d6264384200eb1a0632800758d031908038c89063,
    0x163444688026b1a21c4401258d10d42008ec68868c00476344344402395305c4400c3a605132005dd30288b002ee981444301795a21c4400c3b0a1132005dd85088b002eec2844430177540626400abaa031160055d501888602aec4444c80157622222c00abb111110c056c4c17110031598144c8017acc0a22c00bd6605110c05ec68871100315c2844c8017ae14222c00bd70a1110c05eb501899002b5a80c458015ad40622180ad71111320056b88888b002b5c444443015b1a21c4400958ca11320046c65088b002363284443011b1322264007d8991116003ec4c8888601f6340c4c800fb1a0622c007d8d03110c03cc8a083,
    0xae141c4400ed7110d420076b88868c00395c44344401cb1941c4400ed8d10d420076c68868c00396344344401c56066264012bb0a1132008dd8508530042ec28428302156306344012bb1111a2008dd88888b0042ec444443021363423440103b111116007dd888888603f4b113508017aa06616800b550330b0805a9702711002f5460c650016aa30632100b531a11a2005298d08d0202959113508017b106616800b588330b0805ab302711002f6260c650016b130632100b585a11a20052c2d08d020296321468801bb1a2222c00d58d11110c069909063,
    0xae221c4400f4751113200763a8888b003b1d44444301db1a21c4400f4ad111320076568888b003b2b44444301d761423440133b0a11320095d85088b004aec284443025762223440123b1111320089d88888b0044ec444443022762222640103b1111160081d8888886041540cc4c8019aa06622c00cd5033110c066a8c18d100315460c688017aa30632800bd5183190805e98d08d1002b4c684650015a634232100ad88331320066c41988b0033620cc443019b130634400c589831a2005ec4c18ca002f6260c642017b0b4234400ad85a11940056c2d08c8402b634444c801bb1a2222c00dd8d11110c06d9090a3,
    0xb0ac6a10044585635080212c2b1a8081096858d420088b42c6a100425a1635010212ec09c4401117604e220084bb0271020425d8838880222ec41c4401097620e20408590ac6a10044c8563508021642b1a80810b2858d420089942c6a10042ca16350102166c09c4401133604e2200859b027102042cd88388802266c41c44010b3620e204086c2c28d1004561614688021b0b0a340810d85a11a2008ac2d08d1004361684681021b190a34401158c851a20086c6428d0204363284688022b1942344010d8ca11a0408659d063,
    0x22ec8d1004a1176465002508bb232101284cd91a20094266c8ca004a133646420252ec09c4401217604e22008cbb0270a00465d8138420232ec41c4401217620e22008cbb1070a00465d88384202340bb2344012a05d9194009502ec8c8404a83364688025419b2328012a0cd919080959b027110048cd81388802366c09c28011b3604e10808d9b107110048cd88388802366c41c28011b3620e10808ec2c28d1004b61614650025b0b0a321012d85a11a20096c2d08ca004b61684642025b190a344012d8c851940096c6428c8404b63284688025b1942328012d8ca1190809659d0a3,
    0xb0ac8d1004c585644c80262c2b222c01316159110c098b42c8d1004c5a1644c80262d0b222c01316859110c098bb028d1004c5d8144c80262ec0a22c01317605110c098bb108d1004c5d8844c80262ec4222c01317621110c09990ac8d1004cc85644c8026642b222c01332159110c099942c8d1004cca1644c8026650b222c01332859110c0999b028d1004ccd8144c802666c0a22c01333605110c0999b108d1004ccd8844c802666c4222c01333621110c09ac2c28d1004d616144c8026b0b0a22c01358585110c09ac2d08d1004d616844c8026b0b4222c013585a1110c09ac6428d1004d632144c8026b190a22c01358c85110c09ac6508d1004d632844c8026b194222c01358ca1110c09a59e0a3,
    0x2c6888d100b563443888059b1941a8402b58d10d18015ac68868880ab2b44388803995941a8401b4ad10d1800da5688688806b2b28465002f95941a30016caca0d0300b256888d1005f2b44350802d95a21a220164ad10e2200ae5688688805563443888039b1941a8401b58d10d1800dac688688806b6328465002fb1941a30016d8ca0d0300b2c6888d1005f6344350802db1a21a2201658d10e2200aec688688805563283460028b1941a06013d8d10d4200a2c688688804e50708044,
    0xb1a2234402dd8ca0e220162c6886a100b163443460057b1a21a2202bcaca0e2200e256886a100712b44346003795a21a2201bcaca0d4200b9d811853005aec08c28302d95a21c440173b10311600b5d881888605aec44445802b76222221815d8ca0e2200e2c6886a1007163443460037b1a21a2201bd8ca0d4200bab811853005b5c08c28302db1a21c440175710311600b6b881888605b5c44445802bae222221815d8ca0d4200a6c45885a0051622c42c2028b1a21c44014d899119400a2c4c88c8405050789064,
    0xb086a22c02f58584a32017ac6504e100bd6344346005eb1a21a2202e3a1188c600cdd05429c0066e846111a0307508542c019ba4445a800cdd4213034060ea80c4c803374c09988019baa030b080c1d8888d10066ec28385003376222321018561188c600ceb05429c00675846111a030ad08542c019d64445a800ceb42130340615a80c4c8033acc09988019d6a030b080c2b8888d100675c283850033ae222321018585a1132009ec6428d1004e78c08044
  ]

set_option maxRecDepth 4096 in
private def certLLLLLLR : BTree :=
  .leaf [
    0x2c6888d100c56260b888060b1a21a8403058d10d180176c68868880bae846350803474152168018ba0a90b080c5d4217110068e91146500317488a321018ba604d4200d1d50185a0062ea80c2c203176141c4401a3b11119400c5d8888c8406358463508034ac152168018d60a90b080c6b421711006959114650031ac88a321018d6604d4200d2b50185a00635a80c2c2031ae141c4401a5711119400c6b8888c84063616844c8028b0b4226081458c851a200a2c6428d0205078c080a4,
    0xb1942344030d8d10e220186c6886a100bf6344346005fb1a21a2202fba118e2200c9d08c70a0064e846384203275085c440193a842e1400c9d4217084064ea80c688032754063280193aa0319080c9d8888d10064ec4446500327622232101956118e2200cab08c70a006558463842032ad085c4401956842e1400cab42170840655a80c688032ad40632801956a0319080cab8888d100655c444650032ae222321019585a11a200a6c2d08ca005361684642029b190a344014d8c8519400a6c6428c8405278c090a4,
    0xa5460c6801fd31305c400fe98d02d4007f4c68068c03ea8c6216801fd8530cc400fec2d0654007f6168308c03eaa16232801fd88b0e1400fec65068c007f6328340c03eaa32234401fd8990e2200fec6886a1007f6344344403eb1a21a2201ed46308c600aea2e045c0057518c111a02aaa16142c015d4cc099800aea8583034055546428c802ba9c21384015d519063080aac45888b00575a30346002bb116210d0155899113200aeb5086a10057626442c202ab1a22344015d7110e2200aec6888c840548c988044,
    0xb1321c44033d8d10d42019ec68868c00c963443444063b132226402458990d42011ac4c8654008962643284043b1a2234402458d10e22011ac68868c008963443444043b1321c44020d8d10d420106c6886888080ac64468803f95a2222181f58990d4200cec4c8654006362643284030b1a21c44019d8d10d1800c6c6886888061546428c102ab116222c01cd88b111600dec458843406b5a80b50802db132216101657102e2200b6c6888c84058a0988044,
    0x58d10e2201a2c6886a100cd63443460065b1a21a22032d8d111a2012652d0899008f2968429804694b4214182358d10e22011ec6886a1008b2b2844580449594222182258d10e22010a568888b00832b44444304195a2222c01fcad11110c0fec2d0899006961684298033b0b42141819d8d10e2200d2c6886a1006563284458031b1942221818d4e1119400aea7088c84057622c44c8038b116216801b588b10b080dac4c888b005f6264444302fb1a2234401758d1119400b6c6888c8405aa098a064,
    0x2b85070a009f5c28270804bae141330026570a0983012ac6888d1009f6344350804cb1a21a30025d8d10d1101293a2150b00ce9d10a8580656a884c0d031aae03132019d570189900caea80c2c206376222344023394a0e140119d8888c840875c28270803bb1a21a3001dd8d10d1100ea97026a100635380c4c1030a626142c01b550b0a0640d6b2224cc00635a10a819030b0b4226401b5899113040d6c6428d10058b4c08044,
    0x16344388806bb1a21a8403558d10d1801a6c68868880d363444688050b1a21a84026ca9830a6012e54c18506096d510b8880686a885c28032b5442e108195570189900ccea80c2d006475406161032394a0e22011dd8888ca0088ec444642044b1a21a8401e589830a600eec4c185060775380c4c8032a9c06264018d4e0313040c698987110071542c3850037aa161c2101bd64451a200ceb2228d02067626444c8036b132226081b58c851a200b6c6428d0205ab4c080a4,
    0xae141c44028b3444e2201a99a2270a00d4cd11384206ab1a22344028ba6051a201a9d3028ca00d4e981464206a6a885c4403335442e140199aa2170840ccea80c688066754063280333aa031908199d8888d1008aec44465004576222321022d66051a200f2b3028ca00795981464203ca5c09c4401a52e04e1400d297027084069542c3888038aa161c2801c550b0e1080e2b2228d1006959114650034ac88a32101a589911a200e2c4c88ca007162644642038b190a34401758c8519400bac6428c8405cb4c090a4,
    0x22a198d1009b5c28350804e8a86614c026454330a0c132c688711009d2a60c4c804d9530622c0264a983110c1313a2189900d0d510c2d00676a886161033aae031a201a1d5018ca00ceea80c64206756322344024bb1111160121d8888886091540cc68803cb130626401e5660519400eeb3028c840775380c688034a9c06328019d4e0319080cea85885a0073542c42c2039ad08626401a568430b400ceb421858406762644650039b132232101cd8c851a200bec6428d0205eb4c89064,
    0x2b84271100a75c283508053ae221a30029d7110d11014ac64271100a763283508053b1a21a30029d8d10d110149d81188b00b4ec08c4580577604610982abb1031320169d88189900aeec40c2830557622234402d3b1111a2015dd88888860ab5c08c458037ae04610981ad710313200deb881850606b5c444688037ae22222181ad8c2311600dec611842606b6340c4c8037b1a0614181ad8d111a200dec688888606ac8708044,
    0x2b88171100a95c4435080548ea2222c029c7511110c14ec68171100a96344350805495a2222c029cad11110c14dd8118d100b6ec08c4580597604622182cbb1031320161d88185300acec40c2830567622234402c3b1111160159d88888860ad5c08c458039ae04622181cd710313200e2b881853006d5c40c283036ae22234401c5711111600dab888888606d6308c458039b184622181cd8d0313200e2c681853006d6340c283036b1a2234401c58d1111600dac688888606cc87080a4,
    0x42b1a318053214ad170029a22c64468148d62250b0096223596a004b3588942c0251ae04a32012c454b2e200966b8128c804a36341c440321b1a0e22018e962288b00970235b2a004ba588a22c02552e05132012e054b66200974b8144c804aa6342344032531a11a2018da06c45c00c8d03622e00636853118c032342988c6018ec2d08d100816321468805395909c44029d8d111908148546811d51b28d8d1000000100319888054,
    0x8d8da8402a142570b4014ca12b85840a62235c68804d111ae344026088d71a0413158c171100d419aa350806a56305c44034ab182e2041a4d8d071100cc6c68388806536341c40832d2c451a2014296228d1009f4b11468104fa5c0a264026d2e051320132970289820994c684688067a6342340833a60d9132019d306c89820ce98a635080664c531a84032a6298d404196c2d08d100836168468104195a05c4402a58d11194014ec6888c840a62566c8850da28d8d10000040103198880b4,
    0x222c71a2015111638ca00a888b1c64205435889c44028ab032e2201ad581970a00d6ac0cb84206b35c09c440271ae04e140138d702708409c6c4c388806836261c280341b130e1081a296228d1009d4b11465004ea588a32102752e051a20146a8c18d100d75460c65006baa306321035d31a11a201a298d08ca00d14c6846420684c1b1c44034260d8e1401a1306c70840d0d0a64688068685323280343429919081a2c2d08d1008561684650042b0b4232102158d111a20152c6888ca00a96344464205416bad430474148d8d100010081031988a094,
    0x4a5310b4019652d085300cb2968408b06395162328032caca11160196565088160c72a64468806595a22264032cad11110c18cd8d08d1007d614c42d0065b0b4214c032d85a1022c18ec4588ca00cb63284458065b1942205831d89911a20196c68889900cb63444443063a634234401f588b11160166c45888b00af622c421a055b132226402cd8991132015ec4c885840ab63444688059b1a2234402bd8d1119081544215468b1b68d8d100000010032c988054,
    0x2529889900d12968429806794b42141833ca8b11a201a2565088b00cf2b284443067953223440334ad11132019a568888b00c92b4444430643634234401f9b1a11a040fec29889900d161684298067b0b42141833d88b11a201a2c65088b00cf63284443067b132234403358d11132019ac68888b00c963444443064a634234401fd31a11a040fec4588d100b7622c445805ab116222182d589911320162c4c885a00ad626442c2056b1a2234402c58d11194015ac6888c840ac2444535095b68d8d100000401032c9880b4,
    0xa0a5b31004c9530614c034ba60503281294a1970a00992b4444580697614230502518e84d420111570189820866568388804456322340821c4296cc40132c4c185300d3598140ca04a8a865c2802658d1111601a6b8508c140950ba13508044a9c06260821c35a0e220112a8c88d02087610d445805eb1a2222c02ed8d11110c172c2d089900ad626444c1055b190a34402b58d031a0415460e5a1c2e948d8d100000010032cc08054,
    0x74c0a2640273a6050b40131d3028584098ec28468804e761423280263b0a119081315701899008aab80c4c804455c062608222b1911a2011558c88d10088ac644681044acc0a264027566050b40132b30285840995c28468804eae142328026570a11908132a701899008b5380c4c8044a9c06260822551911a20116a8c88d1008954644681044b1a2234403158d11116017ac68888860bd626444c8056b132226082b58d031a2015ac6818d020ac2566c34381a48d8d100000401032cc080b4
  ]

private def certLLLLLL : BTree := .node 17 certLLLLLLL certLLLLLLR

set_option maxRecDepth 4096 in
private def certLLLLLRL : BTree :=
  .leaf [
    0x162a8a3201a9414b7110096a0a5b88104b2e88946403529432e22012d4a19710209663a1388804631d09c40823195a0e220118cad0710208cc8aa28c806a8852dc44025c4296e20412d9a2251900d5150cb88804b8a865c40825c2e84e22011a1742710208d0d68388804686b41c40823588331a20182c68889900bf6328465005db194232102ed85a11a20162c4c88ca00af62644642057b190a34402c58d03194015ec6818c840ae2d9534c422168d8d100000401032cc09074,
    0x1d3028d1009ae981465004d74c0a321026bb0a11a20135d8508ca009aec28464204d31d09c4402398e84e14011cc742708408e6568388804732b41c28023995a0e10811eb3028d1009b5981465004dacc0a321026d70a11a20136b8508ca009b5c28464204d85d09c44023c2e84e14011e1742708408f0d68388804786b41c28023c35a0e10811ec6508d100c363284688060b194232803058ca11908182c4c88d100b162644650058b132232102c58d031a20162c6818ca00b16340c6420581b3b1042532b68d8d100010081032cc090b4,
    0x95306264035ba6050a6013dd302850609ea50cb88804d95a222640353b0a1194012dd8508c84096ab80c65004855c063210242b1911a2011d58c88ca008cac644642046b1306264035d66050a6013eb302850609f150cb88804db1a22264035570a1194012eb8508c840975380c650048a9c06321024551911a2011ea8c88ca008d54644642046b1a2226403058ca1194017ac6508c840bd6264465005ab132232102d58d031940166c6818c840b22d760b0331948d8d100000401032cc0a074,
    0x1d3028d100a2e98144c805074c0a22c0283a605110c141d8508d100a2ec2844c80507614222c0283b0a1110c141d5018990092ea80c45804975406221824bb1111320125d88888b0092ec444443049acc0a344028d66051320142b30288b00a159814443050ae142344028d70a11320142b85088b00a15c284443050ad406264024d6a031160126b50188860935c4444c8049ae22222c024d7111110c126c6888d100c3632844c8062b194222c03158ca1110c18ac4c889900b76264445805bb132222182dd8d03132016ec68188b00b76340c44305b165a8832a70345d8d100010081032cc8a094,
    0x2c4c185301b5626418d00dab1a0538406d58d10d18036ac68868881af2a6095180779532117003bca99043501ce56818ca00ef2b44388807795a21a22039ca98262601c256814cc00e12a6442d007095a21a840385898254601dec4c845c00ef626410d4073b1a0632803bd8d10e2201dec68868880e762609898070b1a05330038589910b401c2c6886a100e16344344406c324c687025,
    0x58d111a2037ec4c171101bb634435080ddb1a21a3006cd8d10d11036254c16a100f12a60b2a00759530594203a4ad10e2201e2568868c00eb2b44344407495305c44038ca982ca101be56886a100e32b44344406fb1305a8403c58982ca801d6c4c165080e963443888078b1a21a3003ad8d10d1101d2c4c171100e36260b28406fb1a21a84038d8d10d1101bec68868c00db6328444306c324c68a045,
    0xb132234406f58d10e22037ac6886a101b9634434600dbb1a21a2206dca9909c201d9d11170a00f2e888b84207995a21a8403b3b02319401e5d8118c840f2ec40b85007276205c210393b11119401c9d8888c840e562642708076ac445c2803cd6222e1081e6c6886a100ed5c08c650079ae04632103cd7102e1401cab88170840e55c444650072ae22232103958d10d4201bac4588d100db622c468106d324c70a065,
    0x2b888711015f5c4427080aeae141330055d711099102aec6888d1015f634435080aeb1941a30055d8d10d1102aeb8508d0211f6328388108fb1941a22046571111a2023ec688711011f6344346008cb1a21a84045d8d10d4201f2c65068c00f56344344407aaa160c61038570a0a10c1bea8c831a00e15c44285806fb116216103858ca1110c1bec4c885a00e16344445806f464c687025,
    0xb1a21c4407158ca0d420386c68868c01c3634434440e0b1a2234405858ca0d4202b6c68868c015b634434440acb1941c2804858ca0d18023ac650681811b63443888090b1a21a8404758d10d110236568888861176328350807bb1a21a3003dd2a3103441eaa85870a00e363283460072aa161c08837d5190e2201c6c6886a100e55464388106fb194222c038d8ca1102c1c2c68889900e363444443070464c788045,
    0xae205c2805ed71029c202d2b8814cc016f5c40a60c0b1b1a2234405ed8d10d4202dec68868c0169634434440b1ae20632804f58d10e22027ac6886888136e540b85008f8ea0542c046bb1111a2023e5688899011b5c40a708080b1a21a3004058d10d1101f6b80a70140ef5c21280b074aa320c68037d8c2319081dec65088860e96260c29806f504c687025,
    0x2c68871101cd634435080e5b1a21a3007258d10d11038ec6888d1017d634435080b8b1a21a30059d8d10d1102cac688711013f6344346009c9594222184db9502e220241ca81708411b2b4444c808e95a2222184658d10d42020ec68868c00ff6344344407eae029c2803c58d10d1801e6b80a70140e9634444c8072ae221c21037d8ca111601d6c65088860e76340c642070504c68a045,
    0xae205c4405fd71029c202dab8814cc016b5c40a6440b5b1a2234405fd8d10d4202dac68868c016b634434440b5b1a21a8404ebb0231940271d8118c84138e540b85008e72a05c210473b1111940239d8888c8411d63443508082b1a21a30040d8d10d110206b84251900ed5c053850075ae029c2103ad7110e1401c6b88870840e3632844c8076b184632803ad8c2319081d6c6818ca00e36340c642071504c70a065,
    0x57102e2202eeb8816a101795c40b2a00baae20594205cd8d10e2202f2c6886a10177634434600bab1a21a2205cd8d111a20282565088b013f2b28440b09e8ea06264048475030a0c23e56888d101212b44444308fae205c4404358d10d42021ac68868c010b63443444084ae10a14c03c57085022c1dea8c88d100e354644681070b194222c03c58ca1102c1dec4c189900e36260c4c10705050708045,
    0x2c6886a101dd632826600e8b1a21a2207458ca11a0431ec688711018f632826600c1b1a21a22060d8ca0e204262c6504e0212b63282644092b1a2234404c58d10d420256c68868c0124ec4446880a876141c4085458ca0998021ec688688810f5a10a843080ad08542183f56a031160202b50188b00fd5c2135080735a9c907025,
    0xb1a21a84077d8d10d1803aac68868881cf634446880ccb1a21c4406458d10d18030ac6886888181634438880a5b1a21a8405258d10d110286c6886a1012d63443460093b1a21a22048bb0a0e2202a656888c8414d63443460088b1322205843d31a0cc401beb421711010d622c3842084ad40622c03fd899118441f6b8426a100eb5c2135080745a9c9070a5,
    0x2c6886a101e1634434600e9b1a21a22074d8ca11a20326c6887110193296846500d694b4232106b58ca09c2025e565070a01552b2838420aab1a21a8404bcad1119402aa56888c841552b4446500a795a22321053d85a1194022ac2d08c841154b884688072a5c42340839588b0e140216c458708410b62644650085b1322321042d7084d4201dac6888d100f3634446810795a9c9090a5,
    0x1634435080edb1a21a30075b14a902643a2c6887110195634435080c6b1a21a3006258d10d11030daa218ca0129634434600a26a88630884958d111a20266c6886a10128d580c2c20985632234406a4ad1119082a2c6886a1011562644458088b0b42321043d313119401c2c45870a0107622c3850081b1161c0883f56a03132020ec4c88d021015c0546500775a9ca08045,
    0x58d10d4203b18a8c8d101d4c54646810eab1a21c44065d8d10d420316529870a01ab294c38420d5b1a21a84051b54431a2024daa218d021276344468809a66c0a328052b3605190829656888ca01532b4446420a9b1a21a84044d8530e140222c29870841114c4c4688071a6262340838d88b0e22020ac45871100ff622c388107fb132232804358991190821ab80a8d100f15c0546810785a9ca09065
  ]

set_option maxRecDepth 4096 in
private def certLLLLLRR : BTree :=
  .leaf [
    0x2c68871101f9634435080fab1941a3007958d10d1103cac6886a101a5632834600cdb1a21a22066caca11a042f656508d021732b2844430b295a2234405ecad111a202e6568888b01652b4446880af95a2226405658ca11a04212c65088860fd63444688084b1a2222c03f52a3044681eac41985060e96260c298074644c687025,
    0x1634438880fdb1a21a8407dd8d10d1803cec68868881e3634435080d3b1a21a300674ad11110c33656508d1017d2b2846880bb9594222185a4ad111a202ea568888b01672b4444430b195a22264056cad11110c2aec6508d1010d63284443080b1a22344042d8d1111601fec68888860fb634444c807bb1a2222183d588b10b081dec4c185300eb626440d1073644c6870a5,
    0xb1a21c4407fd8ca0d4203dac68868c01ed634434440f4b1941a8406858d10d180342c688688819eec08c6500e69594222c05abb023182838dd8818d101cd2b4444c80b576206321071bb1111a20389d8888c841c163284458081ae04630503f58d111320206b8818c840fd518c18d007aac28542c03cd88b118441d2b11151900f362644681074644c708045,
    0x58d10e220402c6886a101ef634434600f5b1a21a2207ad8d10d420346568888b01a12b4444430d09594234405fbb0231940395d8118c841cb2b4444c80b6762063280723b1031908391d8888ca01c2ec4446420e1ae046328041d7023190820ec68889901055c40c65007fae20632103fd711119401eeb8888c840f7622c4650078b116232103c589911a201dac4c88d100eb62644681075644c7080a5,
    0x2c68871101fd632835080f9b1a21a3007cd8d10d1103e2565089901a72b4444580d395a222218694aca119402f2565088b01712b28440b0b795a2234405e4ad1113202e25688888616f2b4446880b095a2222185757023194021ac65088b01075c08c60a080ae20634404358d11132020eb8818c841016344444307cb106622c03c5883310641dec4c189900f16260c4c1077644c788045,
    0x611b086a082b054a0a70415846c21a8214d0a6162210568530b110853222a118c415aa21660420ad510b30210a660a9085882baa02e140415d50170a0214e1a12819105762223440853b1111a20415ca50898220b4a81962207da626198103ed444643501f6c2d070a00fb6321468807d64b0b87025,
    0x308d90b4042582a5853020cc152c09910268531330083b222ad18042d911568422029d10b5081106a885a84087b5442cc08435d50170a0216e1a1285810775405c08880bb1111a20419ca508990212ec444681102a1331a3003fd0998d1801fa98986a1010b4c4c3508084a817214c040585a0e1401fec2d070a00fd6321468808064b0b870a5,
    0x1846c5190210c152b88810460a95c408822223b1a2044591158ca021cc88ac64210e6a885a8408635442d42040daa216a02206ab80b88811175405c280873aa02e108439ca508990210ec44468810476222340882509991a2021a84cc8d0210d4c4c3508082a6261a84040d3130d404206a05c7110107502e3881083b0b41c44043585a0e20421ac6428d101076321468108364b0b8a085,
    0x46c6088d045a32b0438822d18e821a8116a98c181a08b50d60b11045a85d0585022d58583184116a52c170208b519a0b42045ab190634022d4ac82e20116a3a416a008ba8c6210d045c46b0c88822e22e86428117542c42c208b8a961981045c4cd0ca1022ea8c885a01171564331008b89d21950045d88b1190822e545870841171a34344408bb1322328045ca990e14022e354868c01176344468808b95a21c44045c7510d42022c20cd313119aac6880000000206e88907035,
    0x2a7086620151546432a00a8aa32184605356a10e1402a2c4c868c01516264340c0a6ae221c4405458d10d4202a2c688688814d518c421a0aea8c6210d056545c1084c382a858858415d542c42c20aca9982141870551910b40236a708853011b622c46420aeb1162321056568c1110c382c4c88ca011b5a84445808db1a22344046d7111132023408aa31d0598ac6880000000207888907035,
    0xae221a8406a531a10a602a698d08116151634438880d4b0b4222c054d85a1102c2a2b8887110153634435080a9b1a21a30053d8ca1110c29947488d02117518c44580b0a8b8222c0715463108682bea85885a015b533042980e1aa162068855d51911320242a8c8858411f622c46500adad18222c070d88b118442aec4c88d101216264464208fb1a2234404757111132023ac6888d0211829ac31518942ec688000000801788890a055,
    0x46c0c88d0692328643883491b03223419f2a6438500984e504a7004c4a990a02c246568871101309d80951809895a21421848ab1906340232c4c88ca0130d4a0a2e0098b1322205848d8d111a20261ab01463013163444443091aa322168046588b1190834a545870841a5622c46420cf8d505a3004647502d420230046356c0c96ac688000000020789c907035,
    0xab0366201a654a1c2d00d02a50e068866a72831a20251394185301269ca0c28309295941c4405297604d420296c68868c01552b2838420a155c21c440472ae10e204236c4c88d1013362644458096b132222184ad8d111320252c68888b012763444443092aa322260847ca8b0e14034ec4588ca01a1622c46110cd71506340847c7502d42023a3a816a0211a242eb404a8a2ec688000000801789c90a055,
    0x46c0e344068a36071a203391b038d0219d2a64388809a9532146404bca5a0e14029252d070841492b2838880a395941c280514aca0e10828958c870a0120ac643842090b0b42344051d85a1194028ac2d08c841456344468809ab1a2226404bd8ca11940292c6508c8414953844650090a9c22321048588b11a20346c4588d1019d622c46810ce8d505c2804846a82e108241ca818ca0120e540c6420901642ea22889b46c688000020081789ca09075,
    0x2c6886a102152b282660102b1a21a220814a530e02831e545850321812a2c28430c34ec059880494aca0a160284d8983184157616846110c7b132222c061d8991102c301aa212e04125634444430a1a6342168055ca8b0e1082ddd42150861c7626446500b7ad40622c071c7484d42026c35605630496ac688000000020829c907035,
    0xb1a21a84085d8d10d180412c6886888203294c38500cab1a21a3006aca530e02830d3b016620127634444580aa95a21c210489ad40e220385566071021c1626446500ccb132222c06258991102c306c688899014563284642092aa322168055ca8b0e2202f2545870841735a80c4580e4b1322308858d71031320272c6888d02136242eb20589266c688000000801829c9070b5,
    0x2c6886a1021963443460103b1a21a22081ca530e22032e529870a018d294c38420c695941464051cad10e14024e56887084126ab3038880e155981c40870d85a11a2032ec2d08ca018d616846420c6b1a22264051d8ca1194024ec6508c84127538446880e1a9c22340870ca8b0e1402ea54587084175626446500bab132232105d58d111a20276c6888d101396344468109c15c2aa2288dc46c688000020081829c9090b5,
    0xb1a21a84084d8d10d18041ac688688820b294c38500c8b1a21a8406b589911160356529870141805d8144c80a54ec0626084c1b130e1402b558587022159626444c80c6b132222c061585a11908306c68888b01496328460a095aa322260857ca8b0e1402e2545870a016b2a2c38110b2ad406264072d89911a042d2c6888c8413c11d2ba052918ec688000000801829ca08055
  ]

private def certLLLLLR : BTree := .node 18 certLLLLLRL certLLLLLRR

private def certLLLLL : BTree := .node 35 certLLLLLL certLLLLLR

set_option maxRecDepth 4096 in
private def certLLLLRLL : BTree :=
  .leaf [
    0x2c6886a1021163443460107b1a21a22083ca530e2203265458519018b294c38500c294a61c210614ad10e14025256887084128ac2c38880ad56161c40856d85a11a20316c2d08ca0189616846420c4b194234404bd8ca1194025ac6508c8412d538446500e2a9c223210714a8b0e2202da545871101672a2c38810b3b132232805dd899119082eec6888ca013f6344464209f16a1a1c2a85b46c688000020081829ca09075,
    0x16344388810f95941a8408758d10d18043ac688688821b2a2c42d00c89516222c0654a8b1084c31d3b0171101292b2844c80a595a2222184c2b0b118442bac4c88990195626442980c8b1322141863b5442e140252c68888b014b6328440b098aa3223408573a843116039a5458843417b5a80c4c80e6b132216105ed71031a2027eb8818d0213c244e9604a5346c68800000080182a0988055,
    0x25298711022363443508111b1a21a3008858d10d11044252988d10193294c44c80cb9516214c0664a8b10a0c33254c88d101352a6444580999532222184caa6310b402c153188584161616844c809ab0b4214c04cd85a10a0c266c6888d10197634444c80c9b194222c06658ca1110c332a7088ca0161538446420b094a6226405fca5310b402fa5298858417d626444580a0b132222185058d111a202fec6888ca017d634446420be16d4418e86d232c6880000200818ca098a075,
    0x9530538408a58d10d180452c68868882245c1523031022e0a91818809aa0660683c8d50330341e26c6828c80c1363414640603222a508c409911528462034b8144580c1a5c0a22c060531310b083ca989885841e35911428309194b41c28058d8c851a202c417287230912ac6880000000208cb0b87035,
    0x2c6886a1022f63443460115ae14214188a17054d4204393a216a0221a6a81a8580f63540d42c07aaa606a0643d158c87110184e52844c80d656321c440603222ad180419911568c020b4b8144580c2a9c06328060d313113203f6a85889821f9591144c809894b41c28059ca5a0e1402cac6428d101682e0e3aa848c66c6880000008018cb0b870b5,
    0x58d10d420462c68868c02275c2842831124e88598808227442cc4040d3a2166202026a81b8500f954c0dc0887c2b190e2203194a586a101aaac6438810c36445622c085b4299184442a97028d101995380c6810c7a6262168079d50b10b403cab22285301275911429809294b41c4405d4a5a0e2202e6c6428d1016e117a3a058912ec6880000008018cb0b8a055,
    0x1634435081195052dc2808c28296e108460b82a4e102105c1527081072e0a9380883aa606e1403f9530370841fcac6438880c556321c440622b190e204311a14c8ca021ed0a6464210fa9c06344064d4e031a20322a7018d021914c4c44c80f7aa16226407b550b113043dab2228d101295911468109494b41c4405dca5a0e2042eec6428d10171632146810b816acc612b85a46c6880000200818cb0b8a095,
    0x2c6886a1022d150cc6501138a866321089a7442e2204313a2171102169d10b88110b54c0dc4407caa606e2043e558c87110196ac6438500ca56321c21065342991a20431a14c8d10216d0a6468110ba9c06344065d4e03194032aa7018c84195542c46880f9aa16234087cd68431a2028eb4218d101455a10c6810a294b41c4405e4a5a0e2042f2c6428d10179632146810bc16a81b82c64a46c6880000200818cb0c0a075,
    0x3a6051a2045eb850899022f5c2844581188a86630508a27442e1404253a2170a020e9d10b8111053540e16807daa60703443e8d8d08d101906c6846880c768531988084b4298cc4041da14c622220b4b8144c80c8a5c0a264063d313119403eea8588c221f559114458096ac88a22c04aca5a113202f6c6428d1017a3072d4c4a8b46c6880000008018cb4c08055,
    0x95305c4408dd8d10d42046ec68868c02356344344411a2a0adc44088b5442e140441aa2170842206a81c4c810054c0e16807faa6070b083fcd8d08d10192ac6446880cc563223408662223ad420445314c662022098a63302110a5c0a264064d4e031320332a70189821994c4c4688100aa16232807fd50b119083feb2228d101335911468109994b4226405f4a5a113042fac6428d1017d632146810be12c3510e86d286c6880000200818cb4c080b5,
    0x2c6887110238cd11388811b66889c2808db3444e10846daa217110222d510b8501116a885c21088aa6071a2040153038ca0200a981c642100363423440659b1a1194032cd8d08c8419698a638881114c531c28088a6298e10844697028d101974b8146500cba5c0a321065d50b11a20402a8588ca0201542c4642100ac88a34404d56445194026ab2228c84135296846880bf94b4232805fca5a119082fec6428d1017f632146500bfb190a32105f8b2995d40c09b46c6880008040818cb4c090b5,
    0xb1909a8408ed8ca0d180476c688688823aec08b8420fc76045c2107a3b102e1403f1d88170a01e8ec4438880fc76221c4407a5702319083f2b8118c841e95c40c6500fcae20632807a571111a203f2b8888d101e96308c6420cfb1a06328067d8d111a2033c142872c2d16ac6880000000208cc4687035,
    0x58d02d42047ac68868c023d5c44444311d76045c4407f3b022e1083e1d88170a01faec40b8500f576205c05078bb110e2203f5d88871101eaec4438420f1ae04634407fd702319083eab8818ca01ed5c40c60a0f2ae22234407b5711119083cac6118c841a56340c6500d0b1a06305066d8d111a20342c6888c8419a2b34588388a66c6880000008018cc46870b5,
    0x2c6886a1023f1d44465011e8ea2232108f3b022e220401d81170a01f6ec08b8420fb76205c2807cbb102e1083e5d85071101eeec2838500f376141c21079d702319403e6b8118c841f35c40c688100ae20632807dd710319083eeb8888d101ef5c4446500f3ae222321079cac22e14034e561170841a76340c6500d3b1a06321069d8d111a20346c6888ca019d634446420ce0e46a9a2865446c6880000200818cc468a095,
    0x2568889901f12b2844580f195a22221878bb02319082e6565088861c6ec40c6500b995a2222c071cad111320382c68889901f1632844580f1b1a22221878d702319082e6c65088861c75c40c6500b9b1a2222c071d8d111320382c41985061b5632844430d8b130614c06d58d1111603602764418649aac688000000020964c687035,
    0x12b4444c80f99594222c079cad11110c3c9d8118d10178ec08c6420b77620632805d4ad111160391d8818c141632b4444c80e176222321055d8d1113203e6c65088b01e7634444430f2ae04634405e5702319082deb8818ca0175634444580e4ae206305058d8d111320386b8888c84157632846880dfb194222186d58d111160366c68888861ae218eb34089266c688000000801964c6870b5,
    0x4aca113203d6568888b01eb2b4444430f47604632805abb02318282c9d8818d1016aec40c6420b27622232105658ca113203d6c68888b01eb634444430f4ae04632805ad702318282cab8818d1016b5c40c6420b2ae222321056588b11940376c65088b01b7622c46110d8b132234406ed8d11132036ec4c88d021b02a3450538ca8ec688000000801964c708055,
    0x2565089901ef2b4444580f695a2222187b3b02319402e1d8118c84170ec40c6880b676206328059bb10319082cdd8888ca015aec4446420adb194226407bd8d1111603dac68888861ed5c08c6500b8ae04632105c571031a202dab8818ca01675c40c6420b3ae222328056d711119082b6c4588d101bd6308c6500ddb184632106ed8d111320372c4c88d101b3626446810d9194ac0729a9a86c688000020081964c7080b5
  ]

set_option maxRecDepth 4096 in
private def certLLLLRLR : BTree :=
  .leaf [
    0x12b2844c80fb95a2222c07dcad11110c3e9d8118ca01772b2844580e57604630505a3b1031a202ee568889901caec40c6420b47622232105758ca113203eec68888b01f7634444430faae04632805dd8ca11160396b8118c141695c40c6880bbb1a22264072d710319082d2b8888c8415d632844580ddb184630506d58d111320376c6818c841b420caa94185b46c688000000801964c788055,
    0x12b4446880fe9594226407ecad1111603f6568888861f92b2844580e67604610985ecad111320399d881850617b2b4446880e276222221857d8d111a203fac65089901fb634444580fdb1a2222187e58ca1116039ab811842617b634444c80e6ae20614185ed8d111a2038ab888888615f620cc4580ddb116230886d589831320376c4c88d021b42b1657044894ec6880000008019650708055,
    0x256508d102012b4444c810095a2222c07fcad11110c3fdd811899017eec08c2980be7604614185f3b1031a202fdd88188b017cec40c4430be7622222c0583b111110c2c2c6508d10201634444c8100b1a2222c07fd8d11110c3feb811899017f5c08c2980beae04614185f571031a202feb88188b017d5c40c4430beae22222c05857111110c2c2c65089901bd622c42d00dfb116216106fd8d111a2037ac4c88ca01bf626446420df16d409a846d172c6880000200819650789075,
    0x7423210d061ba0a9014c30dd4218584186e911408b0c375406328061ba605106430dd8888d10186ec2844c10c3ac23210d061d60a9014c30eb42185841875911408b0c3ad406328061d6605106430eb8888d101875c2844c10c3b0b4232806bd8c851a2035c02e570b091aac6880000000209674b87035,
    0x604ea8580d57415230886018856a320355d2228d0218063a128580d575406308860195a0a320355d8888d02181084ea8580d5ac15230886042856a320356b2228d021810ba128580d5ad406308860435a0a320356b8888d02181616846500d9b0b4232806c58c851a20366c6428d101b02d8d30a0a5466c6880000008019674b87095,
    0x3a1191160329d08c843418eea10c4c80ca75086161063baa031940311d30288b018cea80c6110c1762223440623b0a11320319d8888d02183584644580caac23210d063d6843132032ab421858418f5a80c6500c4acc0a22c06356a031844306b8888d101895c2844c80c6ae222340860d85a1194036ac6428d101b413164ac588a66c6880000008019674b870b5,
    0xc0d54e101ac606aa7010d6318a938406b18c549c04358c74251901ac63a128c10d632b4146406b195a0a30435a10d54e101ad086aa7010d6858a938406b42c549c0435a174251901ad0ba128c10d686b4146406b435a0a30435ac2d08d101b9616846880dbb0b4234086dd8c851a20372c6428d101b7632146810db0d98aa220adc46c6880000200819674b88095,
    0x741523280643a0a91908321d421899018ae91146880c27488a3408613aa031940321d5018c84190ec2844c80c5762223440613b1111a0430ab0548ca0191582a46420c8ad086264062d64451a2030ab2228d021855a80c6500c8ad406321064570a11320316b8888d101855c4446810c2b026634406ed81331a04376c6428d101bb632146810dd0d9a243458da46c6880000200819674b8a095,
    0xe82a46880c974152328064ba0a91908325d2228d10192e91146500c97488a321064baa031a20325d5018ca0192ea80c6420c976222344064bb1111940325d8888c84193582a46880c9ac152328064d60a91908326b2228d10193591146500c9ac88a321064d6a031a20326b5018ca01935a80c6420c9ae222344064d71111940326b8888c84193616846880deb0b4232806f585a1190837ac6428d101bd632146500deb190a32106f052e64195c0ab2ac6880008040819674c8a095,
    0x74232264065ba0a90b40331d0548584198ea10c6880cb7488a3280663a4451908331d3028990196ea80c2d00cc754061610663b0a11a2032dd8888ca0198ec4446420ccac232264065d60a90b40332b05485841995a10c6880cbac88a328066564451908332b30289901975a80c2d00ccad406161066570a11a2032eb8888ca01995c4446420ccb0b4226406fd85a1130437ec6428d101bf632146810df119c142a8ad386c6880000200819678c080b5,
    0x2c4c88ca021b62644458105b1322205880d8d111a20436c688899020b634444431012ac0c88d066952864388334d8d0711014cc1aa10a30e8b1322205873b14a8444c3a2c68888861cf622c46420fab116232107c588b119083d2b50188b01695a80c4580b2ae20626405a5710313202c802e31558896ac688000000020969c907035,
    0xb132232808758991116041ac4c888162056344468810eb1a2226408358d11110c408ab0346301a054a1a2e00d046c0d08c867ab1911a2029d58c88d1014d626444580ebb132220587458d1113203aec68888861d14c6842d008cb116234407fd88b11a203fac4588c841f95a80c4580b3ad40622c058d710313202ceb881899016213329802a9c66c688000000801969c9070b5,
    0xb1a223440884a5a1194041e52d08c1420b634444c8107b1a2222c081caca119084051b032e2019c8ca198d00cd36341c44054306a862603a9854c31a01d0c54617100eab1a2222c074d8ca1190839e97108d1011b622c46500fbb116232807ad88b118443c6b5018d101775a80c6810b9b1a22344072d710313202d6c6888d021c62b5457018522ec688000000801969c909055,
    0x2c6888d102232968465010994b42321084d8d11132042256508ca02092b28464210446c0d384068a3286a320341194351821a06c6838880a936341c40854d85a119403b6c2d08c841db634444c80ecb194232807558ca119083aa97108d1011d4b88468108eb1162344080588b119403f6c4588c841fb5a80c6880baad40634085d5710313202dac6888d101c9634446810e4169a1d21a89c46c688000020081969c9090b5,
    0x16264468810fb132222c085d8991110c42a56508d1021d634444c8109b1a2222c0824aca11908408a94385a01a68ca1c0d10d256322344054ab1911a042a2c4c888b01df626444430eeb1a22264076d8d1111603aac6508c841d14c6844c808fb116232807cd88b119403dac4588c221e55a80c6880bead40634085ed710313202e2b881898216e1172b802a8c2ec688000000801969c90a055,
    0x4a5311a2044652d08d102112968465010694b4232108358d11132043256508ca02172b28464210b46c0e344069a36071a0434dd8888ca01a8ec4446420d4b0b42344076585a119403aec2d08c841d7634444c80f0b1942328077d8ca119083be97108d101214b884681090b116234407bd88b11a203cec4588d021e75a80c6500bcad40632105e571031a202fec6888ca01cd634446420e616d6a2a0885b46c688000020081969ca09075,
    0x2c6888d10234a0a5a85811874c09c0888a234465c403cd1a232e201e263a1285810455c05c28081195309c20310ca984e10186c1529898104611b0c6808142e8499802aaa7018ca0142c550a7080e462a85384071d64451a20312b2228d10187626446500f3b1322328078d8c851a20392c6428d101c62d0d3a0c85266c68800000080196b0b87095,
    0xb1a2234408dca983194045e54c18c8422e8d11a7080f74688d38407aa34469c043d55701711021cab80b88110e32a61384062bb1111a20355d8888d021aac152b88810960a95c40884d4e031a20296a7018d0214b0d4c35080b686a61a8405ac3530d4042d6b2228d1018d591146810c6b132234407ed89911a043f6c6428d101cb632146810e516cac510b85a46c68800002008196b0b8a095
  ]

private def certLLLLRL : BTree := .node 18 certLLLLRLL certLLLLRLR

set_option maxRecDepth 4096 in
private def certLLLLRRL : BTree :=
  .leaf [
    0x12a60c68811bb1a2226408cca983194045654c18c8422a8d11c6880fb4688e34087daae02e2204215701711020cab80b88110632a62344065195311a04329846c7110210c2363888106611b1c4088352e05132025ea7018d101495380c6810a462a86344073315431a0439ab2228d10195591146810cab132234407dd89911a043eec6428d101cd632146810e616cac510b85a46c68800002008196b0c88095,
    0xb1a2234410258982e0287fec4c862223ff6340b2a01ffb1a21a220ffca0a6c188486505a64282432909b88112194869a84090ca982c428486568165082432a64381112195a21a30090d80a6c188486c05a64282436109b881121b0869a84090d8982c428486c681650824362643811121b1a21a300909e30486060a6,
    0xb1942344101d8d10e22080ec4c16a1040363443460201b1a21a220ff4a116998048a508b4c882412a0ca708122950653060904a982d42048a54c168182412b44346012295a21a2209058116998048ac08b4c88241620ca708122b106530609058982d42048ac4c1681824163443460122b1a21a220901e30486090a6,
    0xb116234410158990e22080ac6886a1040563443460200b1a21a221003a2229c204b1d1114e02258ec08a8c812c760454608963b10313204b1d8818982258ec44468812c76222340896562229c204b2b1114e022595c08a8c812cae0454608965710313204b2b88189822595c44468812cae2223408961e30486890a6,
    0x58d10e22083ac6886a104176344346020ab1a21a22102d8d111a2062ac68868c031363443444184b1a223440add8d10d42055ec68868882a763444688141b1a21a8409f58d10d1804e6b3104c422576344344412daa16046889758d10d11049aa8c831a0249622c4611121b1a22221890233048609026,
    0xb1a21c44107d8d10d420832c68868c041363443444206b1a223440c5d8d10d180622c688688830b6344388815ab1a21a840ac58d10d110552c6886a1027f6344346013db1a21c4409d58d10d1804bec688688825d6344388812bb1a21a84094d8d10d11049ec6886a1024963443460123b1a22221890a33048787026,
    0x163443888210b1a21a84106d8d10d180822c688688840f6344468818cb1a21a300c3d8d10d11061ac6886a102b363443460156b1a21a220aad8d10d42050254c1888627d2b444443139acc423280955662118284a6c6886a1025563443460128aa161464096d8d10d420496b5088c8424963444458122b1942321090a33048789046,
    0xa9c213840af54e109980576a7084c882b95384468818fb1a21c440c7d8d10d18063ac688688831b6344350815eb1a21a300aed8d10d110572c6886a102876344344414295a223210a952e20e1404a29710708424f542c3508122b1a21a30096550b0d420482c6508ca025163284642127b1a22321091a8444870a046,
    0x2c681710243b6344350821db1a05950109d8d10d11084ec6888d103356340b2a0191b1a21a220c8d8d02e204582c6886a102c12a60c0ca18595a061418aa4a9911844616568888b02a96340b2a0131b1a21a22098d898303284bac681850624f6264461112eb1a2222c093ad30486060a6,
    0x163443888221b1a21a8410f58d10d180856c68868884256344468819bb1a21a300c958d10d110642c6886a102c36344344415f953063280c54a983132061a56888d102b72b444458155b1a21a3009958d10d1104c2b8424e02253542c08d112db10663050902d3048609026,
    0x58d10e22088ac6886a1043f63443460216b1a21a22108d8d111a20672c68868c03272a60c40b190b1a21a840b14ad11110c57e54c1899030f2a60c40b18495a2222c0ab4ad11110c54ec68868c02676260c40b130ae10938409558983102c4b6c68888b025163444443126b1846340890ad30486090a6,
    0xb1a05c4411058d10d420882c68868c042963443444214b1a223440ceba2231320899d111898244ce508a8c817f728454608bfbb1031320575d88189822baec44468815d762223408aed622313204e2b11189822715c212708128ae109380894570a0a3204a2b85051822516308c688122b18463408912d30486890a6,
    0x58d10e22088ec6886a104376344346021ab1a21a2210bd8d10d420656c68868c03292a64408b191b1a21c440b1cad11110c58254c185303172b40c45815a953223440c44ad111320562c6886a1026b63443460134b1322045898d8d0311604aec4c88d1025f634444c8129b086a221890ad3050687026,
    0xb1a21c4411258d10d420872c68868c043363443444218b1a21a840cb4a983116064e54c188863252b44445816295a222218b0ca9831a2063254c188863132b4444c815995a222218abd8d10d4204dac4c188b02676260c443132ae10a305095d8d1113204aaa858711025d620cc650122b1066328090ad3050689046,
    0x2c6886a1044f63443460226b1a21a22112d8ca11a20666c688711033363443460198b1a21a220cbb94149c20579ca0a4e022b8e521350815e72909a808ae4ad1119405fe56888c842fd63443460138b1a21a2209bd8d1119404b2b8886a022416308b881127b1a06340893ad4e486090a6,
    0x2b8886a103415c4432a019fae2219420cf58d10e220682c68868c033f6344344419eb1a223440bc57110e220596c6886a102cb5c443888148b1a21a840a458d10d110512c68868c0277542c42d0129aa322068893d71110b084b6c4588ca025362644611127b1a22321096b244486060a6,
    0xa53813840a3529c0998052694e04c1828b4a703850179a53813300b3529c09830592c6888d102f363443508166b1a21a220b258d10d420526c68868c028d6344344414595a223210df550b113204aa94e0701425d546444c8128a5c4142c09455191132049ac6508c8425f5988285812ab1a223210973244487070a6,
    0xa54618888a3d29c0c18852a951860a8295518c3811147a8b819110a554630c85052ab85071022956328350114ab1941a220a3d7110e22052ac6886a1029563443460147b1a2234409e550b10b084ae96a08116257546442d012ba5c4204c895d88b119084aeb2a088162576264465012bacc4220c895b24448787026
  ]

set_option maxRecDepth 4096 in
private def certLLLLRRR : BTree :=
  .leaf [
    0xae205a808dbd7102ca80692b8816508355634438881b7b1a21a300d558d10d110692c6888d102f55c40b88116bb1a21a840b5b950313048ee3a818584380ec44468823b95a223280e055086cc084d6a8c881a224d622c3850135b1306305093324e486060a6,
    0xb1a21a84119d8d10d1808b6c6886888453634438881b9b1a21a300d5d8d10d11068a56508d103d56344350816cb1a21a220b3b95031320905ca81899047b2b4446881cb95a223280e0d5086d4044cac688888626f4b882660127b1065c05098324e48609026,
    0x2c6886a104696344346022eb1a21a2211458d10e2206eac68868c0359634434441a1b1a223440bdd8d10d4205b656508c843c8e540c4c823e72a0626091bcad11194070a56888c8437f5421b508136ae02a26089952e2099804a2b888898225b63284642131b1a06340897324e486090a6,
    0x163443508235b1a21a30117d8d10d1108aac6887110371634434601adb1a21a220d1d8d10e2205c2c6886a102dd634434441688ea062640e6395031320901d8888d104792b4446501c3ae02a26089a570850b084ca9518684225d620cb80a131b1942321098324e4860a026,
    0x2b8816a103775c40b2a01a7ae2059420d2d8d10e2206eec68868c034f634434441a576046344122d8d10d1805a5d8118d02486e540c4c824272a0626091c3b1111a20909d8888d0247143461710138aa10da8409852e209c204a6b0a131a0271622c3888130acc09464094b24e48689046,
    0xae205a840de57102ca8069ab881650834d634438881bcb1a21a300d358d10d11069ac6888d102f8ec08c688244760463409223950313208e5ca818982472ec4446882397622234091cd701513204ceb80a89822674b88270812aa5c4138089558c231a204cec6118d02267598128c812aacc09460895324e486890a6,
    0x58d10d4208dac68868c04596344344422bb1a21c440ded8d10d1806a6c68868883516344350816fb1a21a300b54aca11908795ca81899047ee540c4c123a95a223440e6cad111908712a8436a1026763444458138ae02a26089852e211a204aec6508ca02676308c681131b1a06340897b24e48789046,
    0xae205a840d957102d1806d2b881681835f634435081b4b1a21a300d958d10d1106be56508d023d763443888171959423210f3c7503194073a3a818ca038f2b4446881ce95a223440e3d5016e0284ca95180a3225b620cb842132a8c0c270896b24e4c687026,
    0x2b8816a103675c40b4601b5ae205a060d758d10d4206d6c68868c0367634434441ae959423440f658d10e2205ca56508c843d31d40c6501c88ea063050e2cad111a2072256888c8438b5c21460a134aa322344094551911a2049ec6508c842696260c650128b1306328093b24e4c6870a6,
    0x58d10d4208cac68868c046363443444230b1a21a840db58d10d1806c6c688688836163443888173959423280f44aca1190879a3a818d1039f1d40c6421ca95a223440e4cad11190871ab8428ca026d5c21460a135aa322344095551911a044a6c41970a0267622c3888131b1306340895b24e4c68a046,
    0x819558310fe405aac8507ea829c7014297414e310a14ca0a7182a0a758d111a205f6829c62142ed63443460176b1a21c440a758d10d180532c68868882972a6438811fa95161a840fe540c703284c6b30250862615085a60c130ae10a22c098b258988860a6,
    0x2068d68c03fb014eb8111f7a0a71c280a8d05389c20535a1617102303414e2708177b1a21a300bbd8d10d1105d2c6888d102a36344346014d6650a3088c0ca5309c207f656888d023ef4a8c3888124a818d464099d40c6a3204caa3038ca026b5c214458133ae10a22c09932589888a086,
    0x813353840fc4099a9c047e2c2d04e1029ed094b508182684a5a808c1588b1132053daa218d10304d510c681182b1a21c440a7b5282a320609a94151823052b4446881f895a223408fc52e20a3204969710518224b5111c4c8136a888e26089b56604a3204dab302518226d5421b888136aa10dc4089b3258989880a6,
    0x2045d4cc03f70346b8111f9a1331a840bad899099805d5a161711030143462708175b1a21a300bab54431a20602c4c88d102a1634438881506ac063210c1ca8b0d4207ee56888d023f34c4c4688123b1161a8409c508b899804e2c4586a1026f58853888134ae02a34409a32589898a046,
    0x2ac6188889dd70a0ca806fab888650837c6a8c381113bb1941a300df58d10d1106f958585182272a52c2701139b1941a220a92b190a3204e54ac84e1027363443460152b1a2234409e58ca111604eec68888862771d28350113aae14216109cc7510d4204eab88885a02732b28388113ab194232109ccad10e2204eac6888ca0272088e20d264d96344000000010374448787036,
    0xae221a840e5d7110ca80712b888650837f634438881cbb1a21a300e258d10d1106fdd80a51822c2e5052701161b1a21a220bf58d11116054ac6508d102f163444458147b1a222218a2550b10344616b85085842a7546442d013fb11623088c2d8ca1190854ec4c88ca027e0b16a10a699963440000000103c444860a036,
    0xb1a21a84120d8d10d1808eac688688846f634438881ccb1a21a300e1d8d10d110701ca0a4e022c0ec2118c215fa54623088cfd8ca11160592c688888628b542c44c1189aa1622608c358ca1110c5723a816a1027d63444458142b19423408ad58ca1190855654c170a027c0b1046a244bb63440000000103c4448707036,
    0x163443508242b1a21a3011cd8d10d1108e2c688711039b634434601c2b1a21a220e0b94149c2058ac68868c02feec0528c115f7622146089cd8ca11a205e6c68888b028d4a8c46111a0aa1622640c3d8ca11160576a8588990309546444c8140aa32226089f58ca1194055ac6508c842a96344464213d0cb82888a519b6344000000400bc444870a056
  ]

private def certLLLLRR : BTree := .node 18 certLLLLRRL certLLLLRRR

private def certLLLLR : BTree := .node 36 certLLLLRL certLLLLRR

private def certLLLL : BTree := .node 71 certLLLLL certLLLLR

set_option maxRecDepth 4096 in
private def certLLLRLLL : BTree :=
  .leaf [
    0x163443508240b1a21a3011e58d10d1108eec688711039d634435081cab1a21a300e358d10d110715d84270222c6e521460a16152b2234409cd8d11132052ac65088b02cb63444443148aa1621610c5d70a1110c56eb88888b0283622c4681188b19423210abd89911a204f6c6888ca027c0b16c68244b963440000000103c4450687036,
    0x2c6886a1047f6344346023eb1a21a2211ed8d10e22073ec6886a10393634434601c8b1a21a220e3b94851940589ca428c842c0e544464213ab19422640b358d11116052695188d1033d542c465018cb194222c0af550b1184462ac688899028754644681141b19423280acd8ca11828562c6888d102816344464213f14d618aa244c76344000000400bc4450708056,
    0x46c0ca118da21598508c8c2c68871103bd2a6428c11d94e5044298eccaca09c206053b010cc429cac6408d11bfb13223408a733284585060698d088322a7622c44c81b4ad08626411846a82a10c6fe3a4268c02a6087ab2c2525363440000000103c5898886096,
    0x8d81b4211ad42b31911115d8d10e22077ec6886a103ab634434441d0b1a21a840c0b5442c284532c6886888300ab8428c823a55c2146411c58ca113205f6c68888862975a10c2c222aad086161114b8a82e2208f23a4268c02a80196242a659963440000000103c589888a036,
    0x11b0368c036c8d81b4211b0b1a21c440f058d10d420759394170143a16344350818266889a300bb9760498845d157085190472ab8428c8237b1a223440a8d8991190853298d088b02af5a10c4c8231b11622608d7b8a82e2208ee3a4268c02ad1d2134601551553080a375a36344000000400bc589888a096,
    0x21598e1408d91b037022371634435081d74e505c280eb27282e1087553a21519029acd1138501756a885c440a5aae10a3209095708518248362644688150b13223280a6d85a11a045da98988d10311622c44c81a9b11622640d3d88b11320689c54171024811d21388815a181b2516265176344000000400bc589898a056,
    0x8566421a22f42b3210d116d8d10e220785ab016a103a7634434601d3b1a21a220e9336050b405d9ab018816298ac6428c81c3563214640e0d8ca10a605dac68888862995a10c2c222fad086161116c6a82a16070e354150b0382189624c234b963440000000103c5898a07036,
    0x10acc88b04648d81c4191b2b1a21c440f135602d420752c68868c03a9634434441d16ac062640a6a7603182852d58c85190384ac6428c81c0b1a2222c0a6d8991190852e98d08ca02b75a10c4c8232b11622608d946a82a16070a354150b03811d21468815b0e143512b69436344000000400bc5898a07096,
    0x2360713206cd1b038982367634438881e3b1a21a840ec4a5a0a3207c252d051823e05d8146881752ec0a3408baab190a32072158c8518239161684688175b0b423408bad2e211a2057a97108d022bd622c44c81b3b11622608d9c6a82a32072235415182390e521468815e7290a3408af077530882a71a36344000010040bc5898a08096,
    0x8d81a1191ab46c0d08c8d4236068464696c68871103b9634434601dab1a21a220ecd8d10e22060d9a2266042ed63284443181563223440e2505a901685dac688888629d5a10c642235ad086321119c6a83116072e2a43622230a23a458422d3963440000000103c5a9c907036,
    0x11b0385a037a8d81c2d01bb46c0e0688dcca5a11a207d8b94289903ed634434601db94b423210fa356031a205413b0185302a25d8142c217d563223440e6ab1911a04732c68889902a162644458151b0b423210bed3131194062ec4588ca037b622c46501bbb11623088dcc6a831320736354189823991521c2d018b08d82308b54d96344000000400bc5a9ca08056,
    0x236071a206f11b038d103748d81c6811bab1a21c440eeca9911a2076252d08ca03eb296846421f56ac062640a7b54431a20545aa218d022a2ac6446501cf563223210e7d8d11132053e868c8d102a343464681151a62623440c6531311a04632c4588d10379622c46881bab11623408dd46a83194073e35418c8439f1521c68818c8a90e3408c607652d082a64a96344000010040bc5a9ca09076,
    0x2b8816a023d55c40b2a01e4ae2059420f2d8d10e2207aac68868c03cb634434441e4729093808abc7484cc08571d85051902af2b28385015cb1a223440bd571030a605a2c68888862d11d053501158aa3220688c24ac22e220562c4c18c143081916981a4a336344000000010414e486060b6,
    0x58d10d420916c68868c04896344344424395941c440bdcaca0a1605aa565050862cee5212708159729093808aacaca0e140575d85051822a76344468817bb1a2222c0b558d11110c59e3a0a6a102b31d053501155b1a223280aed7111130454e561171022a96340c6811540d694c01372a36344000000400c14e486090b6,
    0x8e909a840be474848c605a63a4246062d32b28388817c9594142c0b4caca0a10c5a5ca424e102ace5212701156761414640ab3b0a0a30455ac6888d102f963444458169b1a222218b4c7414d42055a3a0a6a022ad5c4444c8156ae2222608ab4ac22e22055a561171022ad6340c688156b1a063408ab0acc41584376236344000010040c14e486890b6,
    0x3941513045adca0a88322dd1d21440b170b1a21c440f5b9414d40479ac68868c03d3634434441e65290e3088c4ab0b0e2046215858710230d5c40c4c8170b1a2222c0b758d11110c5ae2a0b8426315546442d018a95065c210c44a832e10861ac4c18ca03120d7206c244eb6344000000010414e50687036,
    0x7282a2640b6b941511605bdca0a88162d9634438881ec72829a840f458d10d1807a2c68868883cee521460a15a56161c440c3ab0b0e220616c68889902df6344445816db1a222218b639415194057a3a0a8c142b76344468815eae2223210adca832e14061e541970a030b6340c64215a14ca1894b4a176344000000400c14e50689056,
    0x8e90a3440b9394150b405ce3a4285302e71d21408b171760463280b9caca113205ca565088b02e72b28440b1715290e1680c629487034462d58588ca0318ac2c461118bae2063440b9d8d1113205cec68888b02e5634444431718a82e14c0c645417026462ea8c88d103195464468118b9506622c0c64a833106462ec4c189903196260c4c118b14889d0ab44c76344000000400c15050708056
  ]

set_option maxRecDepth 4096 in
private def certLLLRLLR : BTree :=
  .leaf [
    0x4688c3508d5214b819888a2c68871103e92a2c27081e195160b810e8a7602988452cbb022c442e8ac2c17101c6a11723088a5d8d11110c5d298d088323091a14a7081c6b13223408d556a0319088a22a0b68423080d68328452536344000000010415898886096,
    0x214b8e1408b11a237110347634435081f1b1a21a300f758d10d1107b53b0170a02a2cd1128581756ac05c088a72acc09c208fd56604e0247b422e4650151b1a2222c0bad0ca9184453a98988d102b0e214b50823f710a5a8091ed6a0319408b2c4c88d103471d053888158159a2c0e229336344000000400c158989870b6,
    0x4688dc440d8a3446e2046c6c6886a103e5294c27081ee94a613808f735602e22053cba2251902ee5d1128c11775598138411f2acc09c048fac458899029f614c44c8177b0a622608bbd31311a2056698988d022b2e214b50823e710a5a8091f589911a206c6c4c88d023631d0538881598e829c408ac876951082b31a36344000010040c158989880b6,
    0x10a5c8ca045c8d11c6881a4b1a21c440fad8d10d4207cec68868c03e1634434441ef6688a22c0bba7603194053958584e10392ac2c27011c7b1a2222c0bbd08b9194053a98d08ca03151a14a7081c98d0a53808e3d6a0319408bac4c88d103491505c65018a16b40b15951436344000000400c15898a07096,
    0x11a234e103588d11a7081a64688d3840d0d8d10e2207d938298ca03a89c14c6421d36ac05a840a6d8d11116060a56508c84302ac2c46811caa0a723280bbd08b91a2053298d089903131a14c6811cead40632811a5899118446de2a0b6a1030f1505b508186163a880a14e336344000000400c158a0907096,
    0x2b88868c03f55c44340c1f7b1a21a840fd58d10d1107dea2e0708449f518c464224ea8c62321126550b0e14072aa85870a038f546446111c0a9c2230511bd88b0e22072ac458711038f626446811c0ad42232111bbb0848c6057dca4245c02be0d81c28269d363440000000104176848860b6,
    0x57110d1807ee98d08c143f3634435081fbb0b423210fc98ea11a2054aa2e071104a5518c4688252a8c62321128d50b0e140722a858702238b546446501c8aa3223088e2d88b0e220722c458710238b626446881c8b13223408e2d8d111a205feb8888ca02ff6344468817e16a05a12c71a36344000000400c176848890b6,
    0x5519111607f2a8c888163f5634435081fcb1a21a300fcd8991110c7dea2e07014495518c4611248a8b81c05123d4cc0e108902a660708447b546446501cca9c22328120d88b0e204712c45871023835a303842238b13223440e1d6a1119408e9ca0a89822c01ca0c68228c76344000000010417684a07036,
    0xa63423280fed31a118287f2c6886a103fb634434601f8b0a61c210fb9953113204e6a3188ca04a15170385024da8b81c08925d4cc0e1408faa6607022477546446881cfaa3223210e7588b0e22070ab46070a0473622c38881bfb13223440e4d89911a04719ca0a89902c4e50544c81611690d112b51176344000000400c17684a09056,
    0x5581a6601b52ac0d3108d70a5a89c205d539418c143006b88350815d35c41a840ae589911a2078ac4c88d103b7626446421d2668893300bad8d111908602a8c88ca038b2a2c27081b5951613808d738a831a207163a4268c02bb1d21346015c16a05c12c69a36344000000400c176988890b6,
    0x58d10d42092ec68868c049563443444246ae14234411e58ca1132071ab8888d10477634444c81c5b1a222218dfd8d1111606faa31884342956328444319eae142264107550b10b40832a8c881a240d5c4442c2205b11623280ac589911844552c6888c843080d8d8442b1a363440000000104644486060b6,
    0x2c6886a1049963283460248b1a21a2212458ca1130471ec6508886383634444c81c7b1a2222c0e0d2a31184459294e08c142c9542c44c120aaa162260903d8ca1110c636a8c88990415546444c8207b1a2222c0c6d8ca1190861ac6888ca030c0b15d82a44c76344000000010464448707036,
    0xb1a21a84126d8d10d180926c688688848f632844c81c9b19422218e1d8d111320722c68888b0385634444431c095a21c2109dd2a31194059a95188c222cb5330468818faa162264106d50b1130482ea8c889904116344445818eaa322264102d8ca11908622c6888ca030f634446421850d9c089aa51d36344000000400c644487070b6,
    0xb1a21a84127570a10a6092ab88885064955c284681240b19422608e558ca1110c712b8888d10481634444c81cab1a2222c0e258ca1116067ec688888633f542c42c220fae142161105551910b4083eb88885a0415622c464215ab19423210c4d8991194056ac6888ca03120475a82a30b56344000000010464448787036,
    0x58d10e220946b888899049d5c28445824bae222221925d8ca11a0473ac6508886397634446881ceb1a2222c0e59aa3103444eea31881a228f632844581a0b1a222218d0550b11a04826b8508c8441754644688209ae222328105d8ca1110c62ac68888b03140396262a2cc5634400000001046464c687036,
    0xb1a21c4412958ca0d420942c68868c04a16344344424fb19423280e7d8ca11160736c6508816399634446881cfb1a222640e6d8d11110c732568888862794a8c42d0179a538214c0bcd2a3103445e2a8588ca04216328445818faa162308907551911a20842c688899031f5464468120eb194222c0c658ca1102c62ec68889903196344444318b151a0394b29476344000000400c6464c788056,
    0x163443508266b1a21a3012dd8d10d110956565071102e1634444c81e672a062608e2c75030b088ddd88871102912b443850145ae20614c11558d11110c68eb84289824435c0544c121baa322068902ca8b0e140656c4c18c142a60d8d8a4251a36344000000010464e486060b6,
    0xb1a21a84133d8d10d180972c68868884a9634444c81e795941c210b3b9503132071cd5183034341634444581a8b1a222218d0d7015130487ab80a898243163444443197ae222264105d8d111940636541970143202214572949996344000000010464e48609036
  ]

private def certLLLRLL : BTree := .node 18 certLLLRLLL certLLLRLLR

set_option maxRecDepth 4096 in
private def certLLLRLRL : BTree :=
  .leaf [
    0x2c6886a104d16344346025db1a21a22129d8d1113207a2565070842d0e540c4c81c872a062608e04ad10e14051a56887084289634444581a9b1a222218d158ca11a20666b80a89904395c0544c1215b1a223280c7571111304816c6508c843236340c681185160ccd0ea72236344000000400c64e486090b6,
    0x163443508269b1a21a3012f571030a0c96dd81171022d7634444c81e9b1a222218f2395031320729d85071102cb2b283850164ae20614c117d8d11110c692b80a89824355c2142c2215aa322168105ca832e028646c6508c84320250c2aea32156344000000010464e4860a036,
    0x16344350826cb1a21a3012bd8d10d11095a565070a02d2ec08b88116772a062608e0aa6306340682c68888b034d634444431a5ae02a26410fd70850b40852b80a89824235c4444c820dae222260903ba142634089a545871103216340c68118612234b02b4a176344000000400c64e48689056,
    0x58d10d4209b6b88185304af5c40c28325776045c440b53b022e2045a9ca818990384e540c4c11c276221c440a33b110e20451ac68888b034f634444431a7ae02a26411057015132085ab80a898242d5c4444c8208ae22226090458c231a2064ec6118d023276340c688187b1a063408c38acb12507276236344000010040c64e486890b6,
    0x2c6886a104d56344346025aae20614192abb022e2045b9ca0a89823cd634444431e572a062640e3475030b408e9d8887110295634444581adb1a222218d557015130485eb8428584425546442d020eb18463408ca58ca1190864ac4c18ca02ae0c798b4244b96344000000010464e48787036,
    0x58d10d4209aec68868c04b3634434442587282a2640f44aca0e1405a9d81171022d0e540c4c81c972a062608e1cad10e10851ec68888b0359634444431abae02a26410cd8d111160662b80a89824256344468818fae22226090558ca1194064ec6118d023236340c68118814889314bb1176344000000400c64e48789056,
    0x163443508263b1a21a3013058d10d11097e565071022e32b28384216c8ea0632811e9aa30234467ab8818990461634444581b0b1a222218d757085184488eb8428c1443154644688209aa322344103ca832e10864ac4c18ca02aa0caa0a8344b96344000000010464e4c687036,
    0x58d10d420992c68868c04c35c40c40b25f95941c440b9caca0e1085ba3a818ca047d1d40c60a23b95a21c440a4cad10e108522b8818990463634444581b1b1a222218d7d70851940892b8428c1443554644688208aa32234410358ca11908652c4c18ca02ad6260c650154151a0d82369336344000000400c64e4c6870b6,
    0x58d10d420996b88188b04c95c40c44326395941c440b94aca0e1405b6565070842d71d40c64224095941c440b34aca0e108596b8818990465634444581b3b1a222218d9570851940872b8428c144375464468820daa3223409064a832e14064e545871103236260c68115a154a0396329176344000000400c64e4c68a056,
    0xb1a21a84131571031160986b88188864c0ec08b85017395941c280b7bb022e0285c23a818d1047f1d40c64223c95a21c210a558d1113206dac68888b036b634444431b4ae10a32810cd7085190885ea8c88d104215464468120fb19423280cb58ca11828656c4c18d102b36260c68115814d80392a44a76344000000400c64e4c788056,
    0x2c68871104e35c40c4c8269ae20622c13557103102c99ac6888d103d7634444431ea72a063280e7475031940904d51881a233f5c40c4c8235b1a2222c0dc58d11110c6deb80a8c144475c21460a21eaa32234410558ca1110c66ec4c185302b61912c41a253b634400000001046504c687036,
    0x2c68871104e563443508270b1a21a30137d8d10d1109bac6888d103d92b28445817b959422218bd395031a2073dca818c843992b2844c8179959422218bc58d1113206f6c68888b0375634444431b9ae02a32811258d111160666b80a8c14443538444c818fae22232110758ca11160672c65088863356340c64218b12234b02b4a176344000000400c6504c68a056,
    0x58d10e2209ceb88189904db5c40c45826cae2062219364aca113205f1d8118ca02f6ec08c64217b72a063280e6b95031908735d8508ca02f2ec284642179b1a222640de58d1111606eec68888863775c214688220ae02a32811157015190888ab8888ca04215c444642210b19422640ceca8b11a2067254588d023396340c65018cb1a063210c60b6a20c74349996344000010040c6504c70a076,
    0x2c68868c04f7634434442754e0a53840e9d8d1111607bec68888b03a29ca0a80b1d035460c61125b42c2620c60698d0883240b191527081e68cd094218f257085116084ab84288b0422046ab68152536344000000010465898886096,
    0x58d10d1809f2c68868884ed632844c81dab194214c0e9d8d111a20766c68888b03a5634444431d0353813809239a9c09c0492282d4842629d5a10c4c8170ad4063210b456a03190859eb84288b042618b05b1a29a363440000000104658988860b6,
    0xb1a21a3013ed8d10d1109d138294e103a9634444581f0951613808e8d8d111160751394170a03b26a8c28c824d54c614609265899119085da98d088b0417191527081e894a613808f3d89911a045aeb84288b042d5c2144582151a0ac5ae16a236344000000400c6589888a096,
    0x58d10d1809e6c68868884ef2a2c27011d5b1a222218f6ca5a0a3207d1394150b03aaa970070a2466858444c8c05899119085d298988d0240d294c27011e574284b81121c6684a160796b80a8d0242e0171db0244b56344000000010465898987036,
    0x16344346027a62a31c089404a8b09c2075daa218d023ab634446881db4e50542c0eb35603184476552e04e10492a9702708247b13223280bad85a11a0452e98988d10419622c44c816fb11622608b656a0319405aac4c88d102d15c05468821b162a2b11b29436344000000400c658989870b6
  ]

set_option maxRecDepth 4096 in
private def certLLLRLRR : BTree :=
  .leaf [
    0x18a8c7110502c54638812816a8863440eb354431a0475a54c851903b12a6428c81d4953214608ea2a5c09c2093552e04e0249b614c44c814db0a622608a6d31311a2083698988d0241b622c44c816db11622608b6ca5a0a3207a252d051823d15c05468821cae02a34090e0b9d10599a31a36344000010040c658989880b6,
    0x16344346027862951c0893f4a8b09c2075ac68888b03dcd510c6881d02e509c440fb356031908770d5185190492a98c28c8248b13223280bbd85a11a0453298988d10413622c44c816ab11622640b4d88b1132059ec4c88d022dd5c05468821a11434815371176344000000400c6589898a056,
    0x62a3188893e58d10d180a02c68868884fd632844c11e1b19422218efd8d111a20771ab0189903a7634444581d535382305125505a9016852e829c80a6299191544431eaad4063280b756a0319405b2b842899043a0171db0244b563440000000104658a0907036,
    0xc52a350827db1a21a30140b14a8d4209d2c68889903e72a2c46421e16ac062640ea58d11116075a54c870143b2a98c381124ea0a723280a6d08b91a205da98d08990415294c460a1ebad4063280b6d6a0319405aeb842899043f5c2144c821e1a0a85aa14e336344000000400c658a0907096,
    0x163443508283b1a21a3013fd8d10d1109fec65089903c72a2c46501e2951623210f158d11132076254c870a03b72a6438421db54c61c281292a630e10894ac2d08ca02a161684642150a5c423440c7d2e211a0463e52988ca03d9294c46421ecb13223280b95899119085cab842899044163444688199b1a223408cc8b560f06a1ae236344000010040c658a090a096,
    0x18a8c71104f4c52a385027862a31c4413b58d1111607c654588c143bf296838881f6b1a222640ebca990e10876952e08ca0495426644c8175a117222c0bbd85a1190853a98988ca041ee850c65024594a623088f556a031a205bec4c88d022e15c05465022312155016364a76344000000400c658a0988056,
    0x2c6886a10504c546388828562a31c40942d8d1113207ca54588ca03c12a2c46421e0b1a223440eeb360519407d99b028c843eca98c388825054c61c40928585a11a2053ec2988ca02a3614c4642151a6262344108531311a04842c4588d102f9622c468817bb11623408bdd899119405cec4c88c842e75c054688224ae02a34091206e234882b69196344000010040c658a098a076,
    0xb1a21a8414358d10d180a16c6886888509634446881f6b1a222640fad8d11110c7d2c68889903c5634444581e0b1a222218ef1a9c0e14094152e0702249f414e4298151b13222058bed31a10b4083ab4218d102e7622c4642171ad40622c0bdd899118445eab84289904455c2144c8221161a880a34e336344000000400c65a9c9070b6,
    0x16344350828db1a21a30145d8d10d110a22565071103712b2838881b095a21c440dbcad10e2206ba568870843432b4438881a03538140c8b258ca11a206e6c6508d10365634446881afb1a223210d152a310868596c4c18c142be01adab42322363440000000104662486060b6,
    0x58d10d420a3ac68868c05196344344428795941c440dd4aca0e2206ce565070843492b4438881b195a21c210d19aa30a16059a5650708433d632846881b1b19423210d1d8d111a206eac6888d10367634446421a4a538222c0b358d11190867a545870222c1626446111600d094d15171a36344000000400c6624860a096,
    0xb1a21a84148a22c64468a3d112b222651eec08b88123395941c210d2bb102e2208ce568870a034aa98c08d1144ae046340919d8ca11908696b8818d10467634446501a5a8c620688a2461528c0c5fa315146302fc25450a2328c76344000000010466248687036,
    0x2c6886a1052450b1a318290284ad888946bb022e2208d9d8117102456ec40b88823495a21c280d33b102e2048a152e0519028ca97028c8145b19423440ddd70231a048b6c6888ca034f5c40c681229a8c621680a4588b11a04586315146302ff6264468815f12155302b2a336344000000400c662486870b6,
    0xb1a21a84149a22c6d420a3911636a0251d2b2838881bc76045c441173b022e2048b9d8817110458ec40b88122c54c614640a4aa630a304526b8118d104595c08c68122cb1a223440de571031a208bab8818d0245d517044c8149a8b822608a4ca8b0e22058a545871022c562644688162b13223408b10b314eb0c456236344000010040c6624868a096,
    0x2c6886a1051f63283460289b1a21a22144bb022e2048d5d81171024612b2838421a876205c4411abb102e2208c2568870a0350a98c3811147b19423408da58ca119086aec6888d10369634446501aba546210d0bc588331908586c4c18ca02c21d850a1a30b56344000000010466248787036,
    0xb1a21a8414858d10d180a29112b8ca05112b2838881bd76045c441193b022e2048bdd88171104632b4438501a976205c409152a630e04452ac6508d1036d632846421adb1a223440dad8d1119406b2c6888c843554a704650179b1a223210cfd88b1190858ec4c18ca02c56260c65016015ca8c01951336344000000400c66248787096,
    0x1518c28c81fba8c6142c0fed2a30e0287eac68889903fb634444581fbb19423210fd1ae211a204eaa31870a039b51703850242a8c61c088e5d50b11a2092696a070a0493542c4688246aa32234411fd51911a048f2b2a070a047f5950381123c74c0a3440b1d8d111a20736b8888d10485634446811cb1650195614a176344000000400c6768c909056,
    0xb1a21a3014b06558a3209d53b0188b03045ca1465018135a813841041ad409c2081ec4c871103eb616838811d3b1a223280f758ca11a04742a8c88ca0496e91127082197488938410c58990e20479ab8818ca0489634446881e416514b0e16a236344000000400c6809888a096,
    0x58d10d180a56c68868885289d80c68118336261a840c71b130d420636c4c870a03e1616838811d2b1a223280f858ca11a0474aa8c88d024a32a2c35081987488918c10a4a8b0d42065ec4c871023d3634446811e914d0ec06469176344000000400c6809898a056
  ]

private def certLLLRLR : BTree := .node 18 certLLLRLRL certLLLRLRR

private def certLLLRL : BTree := .node 36 certLLLRLL certLLLRLR

set_option maxRecDepth 4096 in
private def certLLLRRLL : BTree :=
  .leaf [
    0x254c180b442f2a64421321795a0634090bcad11132085e54c1819440d2b40c283206953223089034ad11116081ac4c180b442f62644213217b1a0634090bd8d11132085ec4c1819440d6340c283206b132230890358d11116081ac6888d104081914d8c251a363440000000104b30486060b6,
    0x4a983116086254c188164232b4444c821895a22221908ca983132081e568888b040f6260c458218b1306205908d8d111320862c68888864236260c4c8207b1a2222c103d883318287fec68888863fc0a16829b521763440000000104b3048609036,
    0x254c188b04332a60c40b21295a2226410ccad11110c84a54c189904112a60c40b20595a2222c1044ad11110c816c4c188b04336260c40b212b1a2226410cd8d11110c84ac4c189904116260c40b205b1a2222c10458d11110c816c6508d10407632846421ff0d1a0856b72236344000000400cb30486090b6,
    0x254c185304472a64421321d95a0634410dcad11132086a568888864272a60c2d020f953223281064ad111160826c4c185304476264421321db1a0634410dd8d11132086ac68888864276260c2d020fb132232810658d111160826c68888863fe1c160aea299963440000000104b304860a036,
    0x4a9910a60851d111898232f2b444458214760463408cbbb1031304635d8888d0231b62644298214ac4462608cbd8d111160852b8118d0232f5c40c4c118dae2223408c6d88b11a20806c68888b0401622c46881fe14d522203aa176344000000400cb3048689056,
    0x1d1118990330e888c4c1198760463440cc3b0231a04661d881899031cec40c4c118e762223440c73b1111a0463ab11189903315888c4c1198ae0463440cc570231a04662b881899031d5c40c4c118eae2223440c7571111a0463ac4588d104056308c688201b18463409008ae641510b76236344000010040cb30486890b6,
    0x254c188b043f2a60c44321e95a2226410e4ad11116085a5688888642b2a60c4c820d95306221905cad11110c82ac4c188b043f6260c44321eb1a2226410e58d11116085ac688888642b6260c4c820db1306221905d8d11110c82ac68888b04036141c6881ff18894531ba9176344000000400cb3048789056,
    0x254c18990440e88546501997442a3210cccad111320881d8118ca0332ec08c642199754063280c7baa03190863dd8888ca031eec44464218fb1306264110562151940666b10a8c84333634444c8220ae0463280ccd70231908666b5018ca031f5a80c64218fae2223280c7d7111190863ec6888990405622c4688203b11623409018742c4d423a8b96344000010040cb3050789076,
    0x254c189904492a60c29822295306141910cad111a20892568888b04452b444443221953063441084a9830a0c83a568889904212b44444320eb1306264112589830a6088ac4c1850644363444688224b1a2222c11158d11110c886c4c18d104216260c28320eb1a2226410858d11110c83ac68888b04076328444320414ac2c2834e996344000000400cb324c68a056,
    0x2c6888d1049f63284458247b1a22221923d8ca113048f6c6508886471634444c823db1a2222c11c52a31184451694e08c1428b542c44c1155a99823210ae551911320556a7088ca02b96328468120fb1942321103d8d111a2083ec6888ca040e1a96301144c763440000000104b4448707036,
    0xb1a2234412858ca11160926c6888886491632844c823fb194222191d58d1113208fac68888b047363444443237762223408df52a31194052695188c22291542c44c8159aa1622608abd5191132055aa7088ca02bb546444c8153b194234410858ca11908826c6888ca0411634446422060caa2981351d36344000000400cb44487070b6,
    0xb1a2234412958ca11320936c68888b049b6344444324cb194222c12158ca1102c906c68889904856344444324146c6234409dd2a311a2051a94e08ca028d4a8c4688144a99823280af550b1184456ea7088d102bd5464468115bb1942328106d8ca11828832c6888d1041b6344464220c162a288d344c76344000000400cb4450708056,
    0xb1a2234413758d111160962c68888864a6e505350116cb1a22221921a36061c4467a56888ca04716344445822bb1a2222191445486d40464ac688888644b5384445815cb184634090ed8ca11908846c6818d104182a0d8b09499963440000000104b4e48609036,
    0x2c6888d104df63444458259b1a2222192a39414d4205bdd8118d023cae540b50814972a05a808a2cad1119408e5d8888d0237f6344445822cb1a22221914c5486d42065ab80a89823255384445815dae2222608c258ca11a2088ac6508c844276340c681206148ae90d272236344000000400cb4e486090b6,
    0x2c6888d104e16344445825db1a2222192e39414d4205b6c68888b0488ec08c6811e472909a840b339484d404591d8888d023896344445822eb1a22221916c5486d42064ec68888b044d5c0544c1190ae2222608c4d8ca1194085ac6118d024276340c681209118963149a9176344000000400cb4e48789056,
    0x58d111a209cac68889904d763444458268b1a22221933d8d111160915d8118c143d48d81c68819f95a223441213b111190872ec688899046d63444458234b1a22221919d8d11116089e2a438c22337538444c815eae2223210c558ca1194087ec6508c8443b6340c64220f12234d02b4a176344000000400cb4e50689056,
    0xb1a22344142314a813849d2c68888864e88d1186a11a14688c3508d223606508c6c91b0328463606c6828c81f780a74c098fbd684313206cab42189903615a80c6421a4ad4063210d0d708511606422a0b68423202c683281525363440000000104b5898886096,
    0x163284688280b1a2226413f58ca10a0c9d91a236142350852e306222f46c0ca118d2a1598888c8b50acc4446456ac6438881f7761422640fcc053b014c7eab42189903735a10c4c81b8ad4063210d1d6a03190868ab84288b03220c16b09a322363440000000104b58988860b6
  ]

set_option maxRecDepth 4096 in
private def certLLLRRLR : BTree :=
  .leaf [
    0x16328468827fb1a2226413fca5a11a04a511a232d403668d1196a01ae46c0ca700d9a360653806b8d8d051903f3016a97101f9a5c423440a15684313206ceb421899035d5a80c6881b3ad4063440d758d111a208998a8c29c044d634446882251707282a971a36344000000400cb5898888096,
    0x2c6888d1050b634444c8281b1a2222193aa34465a806990a5c4cc045c852e266022842b31a3011921598d0848c158c871103f0ec4446881f780b563280fe531a111604fab42189903635a10c4c81afad4063440dd56a031a206deb84288b03275c214458192150ae82e16a236344000000400cb589888a096,
    0x314a8a3209e2c68888b04f1634444432774688dc440d4a14b8e1408a91b0350b03768566285823642b3140c919ab190e2207ed58c871103f5022ec6501fb811763280fd531311a204feb4218990377622c44c8236b1162260919d6a0319406a6c4c88d104551521b850195188b058d231336344000000400cb58989870b6,
    0xb1a222641414a5311320a5a5298898252c852e388823142971c40918a3606a3206f10acc5190468856628c1234363414640fe9b1a0a3047f6029d89903fb014ec4c11fda62623440a0531311a04502b4218990379622c44c8234b116226091a589911a208c6c4c88d024631521b8881968a90dc408cb0b4d12889a31a36344000010040cb58989880b6,
    0x31518a3209eac68888b04f5634444432794688cc4c0d3a14b8a1608b10a5c50b04528d81b8501bd42b31c0891aab190e2207f558c871023f90266c6501fd813363088fe531311a204f6c45889904595a10c2d01a7b1162264114d6a031a206f6c4c88d0246b5c05468819410ca05b1265176344000000400cb589898a056,
    0x18a548c144f8c54640d127cb194214c13e58d11110c9f11a2381163568d11c08b1ad46c0e20c8d5a360710646b5d8888d103f8ec2844c11fc81a3610d0fe40cab014c7f2b421858435b5a10c2c21abad4063280d6d6a0319406aeb8428d10334053354c230b563440000000104b5898a07036,
    0x58d111a20a198a5489904fb6344445827db1a2222193da34471a206b11a238d103548d81c4581b646c0e20c8da3b0a113207f5d8888d023f50346c4581fd819563088fd531a11940506b421899036d5a10c4c11b4ad4063280d656a0319406aab8428d103395c21468819b1654d815951436344000000400cb5898a07096,
    0xb1942344141d8d111320a0e52d08d1052b296846812954688e3440daa34471a046d51b03899036a8d81c4c11b5762223440fdbb1111a047ee068d89903f70346c4c11fba5c423440a1d2e211a0450eb421899036b5a10c4c11b5ad4063440dad6a031a046d6b8428d1033b63444688227b1a223409138d04550359b1a36344000010040cb5898a08096,
    0x222561988a22c688888650f2b28468826e76045c44131bb102e20497e56888c844a72b444650247b1942344118571031a046bac6888c844514a704419145b116232810dd8983182884ec4c18c1442203545659522363440000000104b6248606096,
    0xb1a2222c144d8ca1110ca21d81171104d52b28468826076205c409334ad111a2097e56888c844a8ec44388824b95a22328124570231a206d2b8818d0235f63444642229a546210d0a4588331940886c4c18c144241916e62229c363440000000104b62486060b6,
    0x2c68888b05152b44464228895942344137bb022e220991d81171024b72b44468826195a2232112acad11194092656888c8448d63284688231b1942321115571031a206d6b8818d023554a704458149ae2223408cf588b1184485ec4c18ca04456264461121d0f096505171a36344000000400cb624860a096,
    0xa163223451a5095911328d76045c40933caca11908959d88171104cf2b44465025676221c44126570231a04696b8818d1034b622c4681215ac2861610cbd89911a20856b11185a032e18a58b6228c763440000000104b6248687036,
    0x4458ca8c147222565c40a35d81171104d8ec08b88125c76205c4412bbb102e204951d88871024915c08c6811a8ae2063440d3571031a04686a2e089902c9622c468821cb116234090c589911a2085ac4c88d104296264468821112276a0296a336344000000400cb6248687096,
    0x5095b310290444ad888947bb022e2209add81171024b0ec40b88826895a2232812bbb102e20494dd888711049aec443881247ae0463408d5d71031a2069eb8818d02345518c42d0165ac2862640ccd88b11a0487ab11185a03316264468821216951501b2a336344000000400cb62486870b6,
    0x222c6d420a4111636a02520ec08b88826d76045c4412ebb022e204975d88171104b2ec40b88125976141c44124bb0a0e204926b8118d103535c08c6811a9ae2063440d6571031a046b2a2e089902cd517044c1166b116234410cd88b11a04866c4c88d104416264468821fb132234090f8ae342b84156236344000010040cb624868a096,
    0x2858c42d14414256214ca21d81171024c12b28464225876205c441304ad11194096256888d1049f5c08c6811b0b1942321115d71031a206c2c6888ca0457620cc64221ab106632110c58983194086ac4c18ca04301a94390144b563440000000104b6248707036,
    0x4aca11940a2a56888c845132b2846882629594232112d3b102e22098656888ca04b2ec40b88125595a223441283b110e20492ab8118d1036d5c08c6811adae2063440d8d8d1119408b2b8818d023474a8c465014ab1066344112588331a0488ec4c18ca04336260c650217119a23a2229336344000000400cb62487070b6,
    0xb194222c145d8d11110ca2dd81171024d32b2846812639594232112e3b102e2209a656888d104c72b44465025c76221c44127570231a046cac6508c8445b5c40c6881b2b1a22328116d8833190887ac4c18ca043c1d84388234b563440000000104b6248787036
  ]

private def certLLLRRL : BTree := .node 18 certLLLRRLL certLLLRRLR

set_option maxRecDepth 4096 in
private def certLLLRRRL : BTree :=
  .leaf [
    0x2c68888b05192b44464228b959423441384aca11a2099656508c844bd2b44468826495a2232812ecad11190896e56888c8449563284688232b1942321117d71031a206cec6888ca045d5c40c6811a4ae2223408cfd88b1190888ec4c18ca043f6260c65021d1688a505951336344000000400cb6248787096,
    0x58d111320a3ec65088b051b6344444328d95942340938caca1190899e56888d104e32b44465026795a22344128cad111a20932c6508c8446763444650233a54620688a2588331908856c4c18ca042a047458a264b563440000000104b6250687036,
    0x1634444c8290b1a2222c1474ad111908a3656508d104e52b28464226995a223281344ad11190899a56888d1049b2b44464224bb194232111ad8d1119408d2b8818c1436f4a7044c8146ae2223210d0588b11a0486ac4c18ca042d6264468821316872506169336344000000400cb6250687096,
    0x256508d105212b44465029095a22321147caca119409ae56508c144d52b44468826b95a223211354ad111a2094a56888c8449d63284650236ae0463050dc58d111a208dab8818c843714a8c4688147b106632810e58833184486ec4c18d104396260c68121b16b80591264a76344000000400cb6250708056,
    0xb194226414958d111160a4ac6888886522ec08b850272959423281363b022e0289b9d88171104e52b44468826c76205c211373b110e220949d888708449f5c08c6501bbae0463050dcd71031a206eeb8818c84373518c42d0178ac18a22c0ccd88b11844886b10a89903336264468122116828d0e345476344000000400cb6250788056,
    0x2c68889905272b44465029295a223211494aca11a209cdd81170a04e0ec08b84227095a22344136bb102e1409bdd88170844deec44385025076221c211285702319406f6b8118c8437b5c40c6881bcae2063280dd5710319086eaa2e08d102f351704681179b1162328112588b11908892c4c18d1044162644688222b13223409110963aab0414d436344000010040cb6250788096,
    0x655823289d832ac11944ea558194231af2ac0ca118d71ad40d4208dec4c88d02508c2a616142804688c3508d1ca8b1132098dd4216a104c16264468125bad405c2112a5710319407923a4268c02ce23a1a28151c363440000000104b8098886096,
    0x655903289f2545885844f6156622232290ab311119141b130cc40716c2d08d025016264464227742971831115531a0e0446fdd4216a104dd2a2c44c826aad405c2112ad6a02e10894e3a4268c02d003a6b682322363440000000104b80988860b6,
    0x195618d02850d1b0c6813f1560653806c4ab0329c03606b50350823a60d50b88142b0a985c409f91a232d403628d1196a01b0a5c41c4411d4a8b11320991d4216a104bf62644688264ad405c4412fd8d111a209123a4268c02d36344468824316a0832e972236344000000400cb8098888096,
    0x195628c827a94a6226093c85598d1808c42acc68c04606b50350823935a81a8411c589911a20a1ac4c88c844f8852e266022c42971330115d31a0e140719d4216a104c32a2c44c125fad405c44137d89911a0499a3a4268c02d55c40c6501e51551432e16a236344000000400cb809888a096,
    0x68d813309d2c68888b05281a3604cc2752ac0cc0d0db9b130d40470183542c444fd626446422744688c4458d24a8b11304972545889824b12a2c44c1256b132234412f56a02e140971ca0a71022d604d0574948c763440000000104b8098987036,
    0x1a3644c827db1a2222c14aca53113049ec2acc50b04681566285823336261a840e41b130d42071ec4c88ca04f16168468127642971c28117d31a0e14072e545889904d92a2c44c826b95162260933d6a02e140976b50170a04b71d2138881700c4c7095b29536344000000400cb80989870b6,
    0x1294c44c827f0d1b0a70140ca53113049d0ab0331a03706c4c35081c360d50b88140b06a85c40a011a2331303668d1198981b2a5c41c44120ca8b11320975d42166204af2a2c44c8253b1322344132d6a02e20498dca0a71102dae505388816c1650ec06169176344000000400cb8098988056,
    0x4a5311320a0e529889904fb294c44c127d0ab3146411b05598a3048d8d8986a103926c4c35011c9b0b4234413d585a11a049e90a5c7110464852e3881232a5c41c4412152e20e20490a545889904db2a2c44c82689516226093456a02e220992b50171024c8e505388816f72829c408b78b6886889a31a36344000010040cb80989880b6,
    0x1294c44c8281b132232814b4a53113049d42acc70a046a6c4c35081c236261a840e0d899119409f6c2d08d024f8852e285822e4297142c116d31a0e22073a545889904b32a2c44c82579516226412a56a02e2209c2c4c88d024d2e505388816e10cae015265176344000000400cb809898a056,
    0x94a6226093f4a8b10b409d6545885844f25581c4191aa35a8198111dd85a11a209fac4c88ca04f3626446422754688e0458d552e20e1408ee545889824b4ea10b302258b132234412d56a02e1409623a428d102f423ac442224b563440000000104b8098a07036,
    0x346c51904f16344445829694a6226093b9560711606d4ab0388b03686b50350823e35a81a8411ed89911a20a16c4c88ca04f5626446422764688e3440d6d2e20e1408f2545889904c52a2c44c1260ad405c2812cd89911a209563a428d102f75c40c6881ea1651442e149336344000000400cb8098a07096,
    0x94a622641414a53113209e2529889824f05581c4c81b62ac0e2608db1ad40d4208fcd6a06a0247f61684688282b0b4234413c585a11a049e11a238d1036c8d11c6811b6a5c41c4411fd2e20e2048fe545889904c32a2c44c1261b1322344130d89911a049863a428d102f963444688245b1a2234092287489488aa71a36344000010040cb8098a08096
  ]

set_option maxRecDepth 4096 in
private def certLLLRRRR : BTree :=
  .leaf [
    0x655819509d0346c0d184ec558185191a22ac0c28c8d0b0a981a849d983540cc44e88d11850b1a24688c2858d0ba842e1089a5d42170844cf5a80b850269ad405c28133d71031a207a6b8818d103ce0596268344d763440000000104b809c907036,
    0x1956465027d0d1b234413e15606546069cab032a3034c558195181a536261c440e5306a899809e2c4c88c144fc8d11b5081a94688da840d4531a0e220711d42171104e52a2c4642271ad405c2813456a02e14099ab8818d103d15c40c6881e6165044ae329336344000000400cb809c9070b6,
    0x254588d105021a36266027a951623051401560713206b0ab0389903566b5038502406153138413d589911940a06c4c88c845008d11c4581ac4688e22c0d5d2e20e220901d42170a04d6ea10b81126aad405c44135d6a02e2049aab8818d103d95c40c6811eb16c1026ab44c76344000000400cb809ca08056,
    0x94a6234413f865585a80a1654588c1450854a198d01ba2a50cc680dc9aa30e1407311163313037488b198981b962a30b88142d8d1119409fec6508c845094b8838881cc94a623281383a142e1409b252988c224dd19a138881728cd09c440b8d8d111a209c2b88171104d96344468126e1445584696a176344000000400cb8a9c909056,
    0x252988d105072a2c46502869516232114315286a3206f0a943519037654a1a8c11bb35461c440e79aa30e20473d1163711037a88b1b8811bdb1a2234414158ca11940a16c6508c8450b4b8838881cda5c41c408e6ca5311a209ce52988ca04e5294c46422728cd09c440b9c6684e2045ceb88171104db6344468826fb1a223409378b687486a22e236344000010040cb8a9c9090b6,
    0x266c84344aa62a1a30325f0d53106612f9b1a0cc40740272961423a08172c053255a5c09c210e82119ad0307421a9850b04bec550a62125fac88a3280ef4a5a11304956c6428d104aa04b4489225b363440000000104b8aacb060b6,
    0x13364458261099b222c13006a98a320984354c51904c0ac6435081ee529613300f72b190d4207b5111d71104b54b8138881e0a5c09c440efc3530a1609861a9850b04c1591146501e0ac88a3280efca5a1132098652d089904c16321468825a0c5915a2325a36344000000400cb8aacb090b6,
    0x1336221c253099b110e12a06a990328998d8d066203a46c6833101d14447604592dd2e04e2207661a9850324a90d4c2819253501758460ecca5a1132099ac6428d104b61d80b542319563440000000104b8aacb0a036,
    0x4cd8a1609a0266c50b04ce1aa644c82680d532264133ab190d4207c14a584cc03e0ac6435081ef4447634412f52e04e22076a1a9850b04d10d4c2858267ac88a3280ed4a5a113209a252d089904cf6321468825e0c4b5482b45a36344000000400cb8aacb0a096,
    0x2a0ada8413115056d404988c5434e104c462a1a70126256321a840f92b190d4207c558c86a023e2888eb88826244475c4093154e02e2207caa70171103e35380b8811f186a6146413143530a30498ab4218d103e55a10c6881f1ad0863408f8ca5a1132098a52d089824c563214688262b190a3409310b286e581a25236344000010040cb8aacb890b6,
    0x4cd8e1409a4c54346304ae1aa614e02573150d18c12b04e531a2075027298d103a68172a85825d40b9542c12e52e04e140752970270a03a70d4c3888271ac88a3440ee4a5a1132097652d089904b96321468826910551d22169336344000000400cb8aacc87096,
    0x2a0ae22c13215057116098cc5434e104b262a1a70825832a623440eb195311a2075502e54cc04b28172a660258a5c09c440f152e04e2207858aa18ca04d5591146501d6ac88a3280eaca5a1132099252d089904c76321468826a134ba809270976344000000400cb8aacc89056,
    0xa82b89904ca5415c4c12653150d38413598a869c049acca988d103ae654c46811d740b95384135a05ca9c049ae970271103c75380b8881f3a9c05c408f9b15431a209ad8aa18d024d7591146881d7ac88a3408ebca5a1132099652d089824cb6321468826bb190a3409358b6c14331971236344000010040cb8aacc89076,
    0xa82b2e204de5415971026e0d53133013786a9899809b8ca984e103b6ac6438881f444474b50137a223a5a809ba15434cc03b75380b8501f462a85384137b15429c209bab2228d103b70a15a8c81f494b42328137ca5a119409bac6428d104df6321468826e10551d22169336344000000400cb8ab0b87096,
    0x99b146413684cd8a3209b0266c51824d81aa646882720d5323409391b1a0e22076158c871103eaac6438811f5444763441382223b1a049c2a70171103ed5380b8811f686a61464136c3530a3209b21a9851824d8604eb8881f630275c408fb4a5a11a209ca52d08d024e563214688270b190a34093807607542294e236344000010040cb8ab0b8a096,
    0x5415c6882732a0ae3281399505719089ccc54371104e662a1b8502733150dc211399b1a0e220774d8d070a03ba6c6838421dd44476344139a223b19409cd111d8c844e74b8138881dda5c09c280eed2e04e1087761a9871104e70d4c385027386a61c21139d64451a20776b2228ca03bb591146421dd94b42344139ca5a119409ce52d08c844e763214688273b190a328139d8c8519089cc59657503014da36344000402040cb8ab0c8a096,
    0x1d8116a1051eec40b50128d0547582a146bb110d420a34152b60c451b5c08b88828fae205c4094690a3ac850a36b888711051a4295b22228db1846344148a223ac850a3d112b644451e089630aa65a363440000000104b8ac06060b6,
    0xe508a70829005395c089443b102d420a40231d8c22510ec44350828e08d8da301473b110d404a1eb81171105255c08b88128bae205c4094490a569980a42b85071025116308c681289b1a0634414958d031a04a2ca16368c05216344468128814c15415b45a36344000000400cb8ac060a096
  ]

private def certLLLRRR : BTree := .node 18 certLLLRRRL certLLLRRRR

private def certLLLRR : BTree := .node 36 certLLLRRL certLLLRRR

private def certLLLR : BTree := .node 72 certLLLRL certLLLRR

private def certLLL : BTree := .node 143 certLLLL certLLLR

set_option maxRecDepth 4096 in
private def certLLRLLLL : BTree :=
  .leaf [
    0x76045a84149bb022d420a31d8116a02518e521270828a729093809453b0a0d420a29d8506a025151d0528c828a8e82946094557102e220a4eb88171105195c40b88128cae221c4414557110e204a2a561189905152b08c4c128ab1a0634414558d031a04a2ac6888d105276344468828cb1a22340946096a12b22169a36344000010040cb8ac0789076,
    0xb1941c441d5d8d10d420eaec68868c0751634434443a7b1a22344181d8d10d110c0ac6508990567632832a02b0b1a22344159d8d10d180ac2c6886888549588894c429eae044a8c14ed71026260a7519d2e44588087,
    0x2c688711075d634435083acb1a21a301d4d8d10d110e9ac6888d10609282d44432c9b1a21a84164d8d10d180b22c68868c0563634434442afb1a21a84152d80b5110ca6ec6886a105376344346029ab1a21a3014c58d10d110a5d19d2e44786087,
    0x2c650711075b634435083adb1a21a301d558d10d110e96c6888d1060b2845c283302b19419501594a8330a0cac2c68868c05652a60c4432b095a22221952566211a04a7ac65065405335a30350129db1a21a3014cd6a10e204a7519d2e44788087,
    0x2a7016a1059d538426602cea9c2132216554e111a20c1ec688711060f63443444306b1a0538416758d10d180b3ac68868885956340a6602a6b1a21a8415354e10e108a5ec6814e1053d6344346029eb1a21a2214e58d111908a5d4222e4470a027,
    0x2c4c14e10761634434603b0b1a21a221d7d8982e140b42c4c14cc059f6260a60c2cbb1a2234416858d10d420b3ec68868885976260a6602a7b1a21a84153d2e049980a6ec4c14c1853b4c68350829bb1a21a2214ed8d111908a614222e50707027,
    0x55190d420b46a8c845c059b546422c42ccad421464168d6a105a80b36b5082d08599634446882d1b1a21a30166d8d10d110b323a81858458d2b4446422c6ad420c6814cd6620a304a6aa8c866205334c68350129ab1a2232814cd8ca11a04a694222e50708047,
    0xae14118c18cd70a08b80c46b85021a861563444688319b1a21c44188d8d10d110c2ab85031a056d5c2822e02bbb1a21c4415dd8d10d180adac6886888551598842832a3aa32108c94c588b11a04a616a22e445880a7,
    0xb1a21a841de58d10d180edec68868887656344468831ab1a21c4418958d10d110c26c6886a105b3634434602d5b1a21a3015bd8d10d110ad2c6886a105536344344429fb1a2222c14ed8d11110ca716a22e447060a7,
    0x1634435083bdb1a21a301dc58d10d110ec6c6888d1063763443888313b1a21a2218458d10d180b5ac68868885a5634434602b895306321195cad111908bb696a04e0253f54642318299a9c0626414ed8ca11a04a5d6a22e447080a7,
    0x1634435083beb1a21a301db58d10d110ecec68871106296344346030eb1a21a22185d8d10d420b6ac68868885a7634446882beb1a21a3015ad8d10d420aaaa31870a053f634434442a0b1a2222c14f58d111908a696a22e50707027,
    0x2c6886a1077f634434603b5b1a21a221da58d10e220c56c68868c061b6344344430cb1a21a3016a47422cc08bc2c6888d1057f2a60c64232c95a2232117758d10d180a86b3108d025415c2144c129bb194234414cd8ca11a04a616a22e50708047,
    0x2c6886a10777634434603bab1a21a221dcd8d10e220c5ac68868c06216344344430fb1a21a8416c58d10d110b5ec6886a10575634434602b9b1a22344155d8d10d180a8ec68868885454c6844c829bb1a0632814f58d111908a6d6a23248707027,
    0xa5c4117015ed2e208b10af2a6608d1063153843888318b1a21a8418c58d10d110c5ec6504cc057b632826442bcb1a21a3015ed8d10d110af256888d026034b88350129cb1941c4094e58d111a04a716a742446890a7,
    0xb1a21a841e258d10d180f0ac68868887836344388831eb1a21a2218ed8d111a20baac68871105c3634434602dcb1a21c4416258d10d180b06c6886888559542c31112a0aa32206894ed88b11a04a699222e445880a7,
    0x1634435083c5b1a21a301e1d8d10d110f02c688711063f6344344431cb1a22344175d8d10d420b7ec68868c05bb634434602c2b1a21a2216058d10d420ab6c6888990545634444582a0b130630894ed4e10a10ca5d9222e447060a7,
    0x2a3184e025c1518c26602dba8c6132216f54630e204b16a3184c88587634435082e0b1a21a3016f58d10d110b6ec6888d1058b634434602c3b1a21a8415758d111320a8ea31850b053f6344444329fa5c0a32814dd80b4e108a6d9222e4470a027
  ]

set_option maxRecDepth 4096 in
private def certLLRLLLR : BTree :=
  .leaf [
    0x58d10d420f56c68868c07a1634434443c8b1a21c44193d8d10d110c86c6888d105d9634434602e395305c409ac4a982e140d2a56888d106ad2b44464234ba531118c14fd29c08b10a8192c2e445880a7,
    0xb1a21a841ea58d10d180f46c688688879363443888328b1a21a2219158d10d420b9ec68868c05c92b40c65035995305c089aa4a990e204d3e56888c846996260b8112a2b1321c4095058d111908a7d92c2e4458a087,
    0x58d10d420f5ac68868c07a5634434443c7b1a21c44194d8d10d110c82c68868c05cb634434442e295305c441ae4a982e140d4256888d106b52b444688357ae10a14c150560c4ca10a7592c2e44788027,
    0x1634435083d7b1a21a301e9d8d10d110f1ac68871106552a60b84236bb1a21a301734ad111908daa54c170a06a32a60b84234e95a223441adcad111908d36c4c170a05435181a7082a0acc41c40951d8116e220a6d92c2e44788087,
    0xb13213841e7d8d10d180f3ec6886888795626426602e895321c051b658d10d420ba256888c846d92b40c68835f95305c281afca990e220d4a56888ca06a5542c350829fa8c6133014fd84351908a5d92c2e4c60a027,
    0xb13053841e758d10d180f3ac68868887976260a6602e995305c051b6d8d10d420ba656888c846db2a60b85035d95a063281aacad111a20d7654c871106ab6340c6502a3b1321c44151d84351908a6192c2e4c787027,
    0x1634435083d8b1a21a301e6d8d10d110f3254c170a06df2a60b84236e95a223281b7cad111908dba54c171106bd2a60b84235395a223441af4ad111908d4eb8428d02545542c35082a2b086a32814cd88331a20a6992c2e4c788047,
    0x2068d29c0743034684e139fb1941c44192d8d10d420c96c6886888648e505429840f6a831a30207b9485116103daa44654081f2b4446883a195a223409cfd2e205a10a7192c4c44588087,
    0x62234a7021ab111a53810d2c650711064d63443508326b1a21a22191b5418d181041ca0a853081cd52232a04107290a22c2074ad111a20e8a56888d027414388c4c829eb184626414fd8d031a20a7d92c4c44788087,
    0x1634435083ddb1a21a301ed58d10d110f65d3107102554e1a844c12ee56160c6815658d10d180bbac68868885daea8438882a7b1a21a30163566211304aaec6888886559542c40d12adb1a22221954551910b40a9e5650711054b634446422a41542580d4a8eb1a20000000081ba22e44788037,
    0x254c84e107b9634434603dcb1a21a221edca990e140aae54c850b05552a64280b2a9953214641574a990a02cab654c8519054d2a6428582a7b1a2222c15758d11110cab6c6888d10557634444c82aab1a22221954d8d111320a9ec68888b054d634446422a501a86305285db1a20000000081ba23248707037,
    0x654a23051ed22e511828f71a3288c847b4999446423dcb1a21c44177ab0b06340f694a5831307b4ac6418d03d952b20c4c1ecd8d10d110b1ea8588ca0555546446112a9ae222308956588b11a20aaac4c88d02553634446812ac0509290da8a9b1a20000000081bb14244786097,
    0x2ac62068977a2ec10168f75172880a67ba6a8c46112ef4cd8210d1eea6651084cf7558588d027baa52c44c13dd31aa2221977ab1911a20f754ac889907ba63a844582efaa162161155d2d41022caaea8c885a05574b8840992abb1162321155d6541102caaec4c88ca0557598844192ab06a81b0d5262b1a20000000081bb24448787037,
    0x95a053841f2d8d10d180f96c68868887bd2b40b8502c595a054059604ad02a320ad6568150b05732b40a80b2b495321c44153d8d111a20b16c6888886581634444c82b9b1a2222c15ad8d11110cad2c4c18ca054f634446422af0444846d988db1a20000000081e222e4470a037,
    0x58d10d420f9ac68868c07c9634434443df54c0cc6818ed8d10d180cb2c6886888656ec2138812dab1a21a2217858d111160b1ab31085305af634444432c1aa16206898fd8d11110cada52c27110593634446422b001a86205c4cdb1a20000000081e222e50608037,
    0x953053841f1d8d10d180f8ec68868887c12a60b8502be9530542c15d4a982a02cade54c151905872a60a80b2c295321c4415358d111160b0ec6888886585634446882beb1a2226415d58d11110cadec6818ca054d634446422b1058a1d494263b1a20000000081e222e50707037,
    0xb1a21a841f3d8d10d180f8ac68868887c32a60b8882bf9530542c15c2a606a320c79d84271105a8ec2138812d356321460953d66211a20b52b3108d025a7634446882bfb1a2222c15c550b11320c7aa701898254f634446502b2b1942340964088c0296dc48db1a20000002005e222e50708057,
    0xb1a21c441f54a982d420fa6c68868c07d3634434443e854c0e32818e4a983102caedd84289825b12a60c40b2c47542222c153d66211064b62c6888886589542c468831cb1a2222195dd71031320a9ec4588c22609634444432b302a6660528cdb1a20000000081e233048609037
  ]

private def certLLRLLL : BTree := .node 17 certLLRLLLL certLLRLLLR

set_option maxRecDepth 4096 in
private def certLLRLLRL : BTree :=
  .leaf [
    0x19b022d405b2cd8106a12d2a9c21c4419858d10d420cc2c688688865ae52114e02d97290827096952e211320b66971089825a5542c44583028a90d95018158d11110caf2c6508d105b3632846812d2143444c5c68db1a20000000081e274244689037,
    0x66c0a34416b336051a04b56a708711066363443508331b1a21a30197d8d10d110cb9ca4289905ace52144c12d572a2234095352e211320b5a971089825ab542c4688305b1a2222c15ed50b11a20c0ec6508d105ad632846812d5b1a06260953069c04585c48db1a20000002005e274250689057,
    0xae221a3019e57110d030cd6c6886a1067963443444335b1a21c4417dbb0146341059ca0a313082d634444432c7aa162308985d51911844adec4588d02617626446812b7060ae90d4711b1a20000000081e31424458a097,
    0xb1a21a301f858d10d110faec6886a1067d6344344433376108c6820db9414626105694e0898278b542c465030c8ea0542c195d2e210b08b4ac6508d105c12a60a8c12f014c4408d46a9b1a20000000081e314244686097,
    0x1634434603f1a53821419f858d10d420cfec6886888665634438882fc72828c4c20bbb0146341045d88831a07b3542c465030da53822609e1d51911940ae2a8c88ca056d632846812dbb1a223409600a6c0318d4751b1a20000002005e31424468a097,
    0x2b88868c067b5c44340c334b1a21a8419ed8d10d110cd1d80a31a0826e5051898413b1a21a2217898ea0e220bbea8588c2261f4b50460a3baaa32232815d588b11a04c3eb2a08c84775626446882ba110aec0ca68cb1a20000000081e31424470a037,
    0x1634434603efb1a21a221f658d10d420d02c68868c06776344344433672909c40a0ebb084a3050694ac871107b3542c4650314ae222321162588b11a20c3ac4c88d10569634446812c1062a110dc519b1a20000000081e314250606097,
    0x2c68868c07db4a7042833ebb1a21a841a0d8d10d180ce2c688688866ee521388841e72909c40a0a39510e204f6ea8588d1062b4a7044c13c0a5c4216816b551911a20aeec6508d025bd598842d02d4b1a223409610a8c02d8dc499b1a20000002005e314250687097,
    0x58d10d180fba95188816675518c44c8334b1a21a3019d58d10d110ce5d8425190832e521388141352b21c441eed50b11908c5a96a08c147774b8846112d8b1162340988565411908ee6c4c88d10573598846502d706c5408d425db1a20000000081e314250707037,
    0x20e1b110d2bec6886a1068f63443460343b1a21c4417ed8d10d180bcec68868885e4ab8417104a255c20b8824fd40c71844f5233426a106ad1d21284334c00d9650d18d1b1a20000000081e31569480a097,
    0x20e1ad1112b6829c898268763443460344b1a21a221a158d10e220bf99b028c225e4ac6418d04a156320c68250540c71844f463342460669719a1230334a0889604d9899b1a20000000081e315694a06097,
    0x42336340a5fd8d10d420d22c68868c068ad0b0a7082f3b1a21a3017a27602e204d0d58c831a0966ac6418d04b1a1c46344167d40c70b40f4ea06385a07a519a127083558e909c441ab8c29944a8c6d1b1a20000002005e315694a09077,
    0x20e1a50712a1070d2838955414e44c1342b1a21a221a358d10e220bfec6886a105ed634434602f555c22340a51d40c71a04f26334288866b11521a62134f00baeb091911b1a20000000081e315a98886097,
    0x41c35a8425ea0e1ad4052f6c2d08990600c8b135082fa64589a8097d58d10e220c01aa2171105f4d510b8812fa56321c4425eab190e2052f6971089905a34b8844c12d1a888e3441ec544471a04f62334289906bd19a144c135e8a90e3441af454871a04d784b0a0d8ae94a1b1a20000080205e315a98a08097,
    0x20e1ae141309070d702298298b0c68834866509c2817bb42c31a20bf6c6886a105ee8d11c6503486688a32817eab190e22130958c871029834c4c4688307b1162264193505391160c9ac458899064b19a1468835f8a90e3281af8c217038ab255b1a20000002005e315a98a09057,
    0x2119ad1812f908cd684297963443888349a0a722641a4322c51a04bfec6886a105f5634434602f9b1a21a2217c2ae10e2212e15708711096d4388c6502d0a818e3441ebd40c71a20f5a23438ca06bb1d21445835b8e90a22c1ad0a6a8018d3acab1a20000002005e32589888a097,
    0x2ec41330154972a0e044bb4d7104e1055263a838812ed5616118c152294b08b80a92c6886888603632846882ef31d41c44177d8d111908b1e3a5068c05535c2846112ed8ea21a301534aca0d420aa6c6508d025db2b4435082a605011b31a88db1a20000000081e36424470a037,
    0x163443508403b1a21a301fe58d10d110fd6c68871106b16344344434d95305c4096258d111160bc2c68888865db634446882eaacc421419dd550b10344b0ab8818530597622c46812b11728600dcb51b1a200000000820a22e445880b7
  ]

set_option maxRecDepth 4096 in
private def certLLRLLRR : BTree :=
  .leaf [
    0x2c6886a10809634434603fdb1a21a221fa58d10e220d66c68868886992a60b8112c295a05c0515a4a990e204ab6c6888d105d7634444432dbb1a2226416bd8d111160b4ec68888b0597634444432ca1744600dd8a9b1a200000000820a22e447060b7,
    0x163443508405b1a21a301ff58d10d110fcec68871106b56344344434b76108c4c169d66211a04efab3108d027691d08a3182f0b1a2222196954e031320ec2c68888b05992a0cb8812b01484a10dca8eb1a200000000820a22e44708037,
    0x2c6886a1080d634434603ffb1a21a221f958d10e220d6ec6886888694ec2118982d495305c21160cad10e108aa2b3108d1077f598846813b6b1a2222c16a550b10b40b06c68888b059b5a8446813afb1942340957894b00a71cb51b1a200000020060a22e447080b7,
    0x2c6886a1080f634434603fbb1a21a221fb58d10e220d72c68868c06a76344344434e76109c4096c58d111160bbab3108530773634444432dcae14216115dd71031320b42c4588d1055f632846812b00a98600ec54bb1a200000000820a22e50608037,
    0x58d10d421022c68868c07f5634434443f7b1a21c441aed8d10d180d4ac688688869f2b40b8502b995321c4415758d111160b7ac68888865bb634444c82d8b1a2222196ad8d111a20b42c68888b059d634446422c806870369226cb1a200000000820a22e50707037,
    0x58d10d421026c68868c07f3634434443f8b1a21c441af58d10d180d46c68868886a0ec2138812d756161464156d66211a20ed6b3108d02767634444582d6aa16226416258d111a20b46b5088d02761632846882b2b1942340958888b02971c48db1a200000020060a22e50708057,
    0x58d10d42100ac68868c080363443444400b1a21c441afd8d10d180d56c68868886a92a60b8882c395a05c2815ad8d111160b82c68888865bf634444c82dab1a2222196cd8d111320b3ec6818ca059d634446422c906c5100da265b1a200000000820a23248707037,
    0x2c688711081b6344350840cb1a21a30205d8d10d11102ac68868c06af634434443567610a26096d2b0b11a20ab2b3108832777634444432e1aa162344160570a11a04adab881899059f632846422b3046ac5ad290bb1a200000000820a33048609037,
    0xb1a21a30207d8d10d11103ac68871106cf63443508364b1a21a221b0b94845380b56971089907794b8844c13b18e845a3015858ca11908af2541951826576340c4c82ce14c4840dc68db1a200000000820a74244689037,
    0x163443460410a9c22141a0758d10e220da2c6886a106cb6344344436072908a7016b394845380b49d85031a05db4b8844c83bda5c422609d9550b11160acaa85888b0561632846812b4b1a223409650aac0444dc751b1a200000020060a742446890b7,
    0x2a70885308215384428340fb1a21c441b4d8d10d420d9ac68868c06c7634434443627290a26096cb94a11a04aa6971089907714b8844c13b7b194232815ed50b11a20acec6508d10571632846812b7b1a22340967066c02c2dc48db1a200000020060a74250689057,
    0x16344350841bb1a21a3020c58d10d11104654c1710264f6344344436a95305c4098f294165380cb1d85031a056d2b4438422d2b1a2234417658d11110cb8ab842853056b542c40d12c114a8830ccb51b1a200000000820ac2e445880b7,
    0x58d10d421072c68868c082b6344344441495321c0899458d10d180db6c68868886d92b40b8422d756161464161cad10e140b4ec68188b05cf634444432e4b130630518fd8d031908b66c4c88d10639634446502d5102645a544e1b1a200000000820ac2e50606097,
    0x2c6886a1083b63443460416b1a21a22209ca982e220ca6c68868c06dd6344344436b76109c4095d2b0b0a320b01ca116a105e1634444582e5b1a22221971d70851304afaa85881a2589620cc6812a400aacc0d454bb1a200000000820ac2e50608037,
    0x58d10d42107ac68868c082f6344344441295305c4419558d10d180dbe54c17084640ec2138812b995a21c2816a2b0b0a320b0ac68888b05cd6260c642321ae10a26415fd89831908c76c6888ca05ad5c2844c12bbb18463409528913a5005c751b1a200000020060ac2e50608097,
    0x95a0538420d58d10d18106ac68868888332b40a8c82e895a0542c174ca982e028c895843702258b2b40b8502da95a21c4416c58d111320ba6c68888b05d162644642322b1a0632816c550b11a04b16c6888d105b5610d46422a50e040c65232bb1a200000000820ac324c687037,
    0xa538214c199529c10a0ccdec6886a106e96344344437072908c4c20a3b01423450463a1150b06595464465030aaa32232818452e210b08ec6c6888d105bf598842c23b402b4e88546a9b1a200000000820b14244686097,
    0x163443460420b1a21a2220fd8d10d420dd6c68868c06e76344344437172909c40a0d39414e2050594a5871107b554644611312ae222321170d88b11a20ad6c4c88d10613634446812dc023b9505c519b1a200000000820b14250606097
  ]

private def certLLRLLR : BTree := .node 18 certLLRLLRL certLLRLLRR

private def certLLRLL : BTree := .node 35 certLLRLLL certLLRLLR

set_option maxRecDepth 4096 in
private def certLLRLRLL : BTree :=
  .leaf [
    0x294e085306714a704283333b1a21a841bb58d10d180dca94e085066e0e505388841772829c40a0ab94a0e204f7294e0898263954644688313a5c421681dc551911a20c46c6508d02587598842d03b5b1a2234096e8c83a2d85c499b1a200000020060b14250687097,
    0x2c68868c085763443444422b1a21a841c6d8d10d110de1ca4231307fce52118983f876140c681fe4aca0a304d823a0a50b06a14b8842833b200aa586d4951b1a200000000820b14c445880b7,
    0x58d10d1810b2c68868888476344350838cb1a21a221bcc7484a160d91ca4231307f6ec2818d03f6959414609b0c7414a160d4a951888867872b08a8c834f0169a8aca711b1a200000000820b14c445890b7,
    0x57102d180e3ab88168186ef6344350838eb1a21a221bbb94846260ffdca4231307e4ec2818d03ff76140c681f947414a160d2a9710853076d2b08a8c834aacc0a1681db0a6a0196d4951b1a200000020060b14c446080b7,
    0xb1a21a30216d8d10d111086565051907372b2818c237872908c4c1fcb94846260fce565051906caec2818d03f58e82942c1a8c7414a160d2e97108d107752b08a8c834cb1a0634416d8a9d15850c8d1b1a200000020060b14c447080b7,
    0x58d10d1810a2c688688884d6344350838fb1a21a301c058d10d110df54a437102882ac2c28c84405616146421f551911844c4654194e106ab6260c68130a023b60a5a519b1a200000000820b14c50606097,
    0x58d10d1810a6c688688884963443508391b1a21a301c0d8d10d110dedca427102804ac2c28c84395616146421b35419190903e9710853076f2a0ca70134b0299586ca50db1a200000000820b14c50608037,
    0xb1a21a3021539414e1090a6c6886a1072563443460382b1a21a221bd39484e2050055858519087eac2c28c843d8e829c409abd2e210a60ee2b8888d025c32a0ca708354b1a0634096f8ac2944a546d1b1a200000020060b14c50608097,
    0x72829c2821358d10d111096c6886a1072163443460383b1a21a221be29486e20511d58585190870ac2c28c84378a82e3211ae52a311160f0254194e026992a0ca70134a060b602da50bb1a200000000820b14c50609037,
    0x16344346042772829c2121258d10d420e4ec68868c06ff6344344437e72909c40a002b0b0a32111958585190886d50646504108e829c409ab52e211a20eee54194e106a32a0ca70834fb1a063409700a81944acc48bb1a200000020060b14c50708057,
    0xb1a21a8421858d10d1810bec688688885cec08b850425b1a21a221c229486a3051154a435182888ac2c388843a8a82d3809a9454169c04d429518883278b2a0cc60a3581085586d190db1a200000000820b15048609037,
    0x2b8816a1070f5c40b460389ae205a061c2d8d10d420e26c68868c070f634434443855290dc08a2629486e04512958587102898ac2c388144a8a82e3051ad52a310344f1254198c846b55181c0993c406c42a0da263b1a200000000820b15050687037,
    0x57102d420e22b88168c07151d21380a387b1a21a841c558d10d180e225650708470ea521b8504505290dc08a27ab0b0e2211415858710289f1505c61135faa322344189d51911a20c4a54198d026bf6260c650313b13063281890a5d9008ab25ab1a200000020060b15050687097,
    0x8e909c441c547484e140e2e3a4270147136344350838bb1a21a301c34aca0e108e154a4370a08a6a521b81145256161c44225ab0b0e2211262a0b8ca06bd1505c61135daa32234418ad51911a04c5254198ca06b72a0cc650359b130634098b0911a408da353b1a200000020060b15050689057,
    0x106650a16948d41484e12f8444aca8c1a1d8d111a20be13b013106686ac2c08994a4a54622641d7c64548b80d3aa3038d027971505a64434e18296c04c6d1b1a200000000820b15694809077,
    0x4199626425758d10d180e51a1618990748cd8127082f74688d3841a435602a304bd956602d40956ab3016a04a6a6262344167344590a61041a22c853081f588544c83cf8e8294641a9078aa06ad9911b1a200000020060b156949090b7,
    0x20ccae0292d6829c89825e6d094a6602f2a0a7220597b58d111320bd6c68888865e4ac2c18984b256160c4c25a464549980d52b30285847915085c2833d002a960a5a899b1a200000000820b15694a06097,
    0x41995a84256505391320be9912a46305e8d0b0c4c83a3b1a2234417ca34471a04d0958583130952ac2c18984a7a54622641d8464548b80d46322a45c06a1588544c83ce8a82e3441ae0c2a944a4c6d1b1a200000020060b15694a09077
  ]

set_option maxRecDepth 4096 in
private def certLLRLRLR : BTree :=
  .leaf [
    0xae221a841cbd7110ca80e5ab888650872b63443888397b1a21a301cb58d10d110e55d8428d0283ae52144c141db1a2222197dd8d111160bbea85885a057d546440d131aae222161175588b11940afac4c88c22635634446422ea10d4406d3929b1a200000000820b244486060b7,
    0x14a7044c833fa538222c1a0d29c1102ccfac68871107314a704458376a53822059ba39485132107ac68888b05f8ec21468141b761423409eed50b11320afe94e08c1463f546444c831ba5c423281ded51911320c66c6508c8458b598846503bfb1a22321175878d06049a8e9b1a200000020060b244487070b7,
    0x2b8816a027395c40b2a0399ae2059421cd58d10e220e72c68868c0735634434443997290a260a03c74850b08d9dd8508d1080f2b2846503678e82a2609aed51910344c6656118d106bb6260c60a319068429cd3931b1a200000000820b24e486060b7,
    0x58d10d4210cec68868c086563443444431b1a21c441ced8d10d180e6e56508c8471ae52144c84097290a260a02caca11940da1d8508d028071d0544c835e8e82a2609ad52e211160ef6b88889825d52b08c681359b1a06340975870aa40ad3911b1a200000020060b24e486090b7,
    0xae205a841cf474850b40e3a3a42858471d6344388839e959423281c74aca11908e39ca42899080ce52144c1406761423442033b0a11a0501a3a0a89906b71d0544c135ba5c422641dfd2e211304efe56118d106b72b08c68135bacc0a3441dfd66051a04efc56621610d3b11b1a200000802060b24e486890b7,
    0x1085d60c4972842eb0624b7a0a7230517eb22550b08bfa829c80a65ff634446882ffb1a2222c17f58d11110cbf556606a1096eab3035084b9888ae0689acd66051908f56a10b88167ab1d0542983591484c34d1929b1a200000000820b258988860b7,
    0xae221a301d0d7110d030e82c6886a10743634434443a0b1a22321180d8d111a20beec65071105f7634446422f18e84533015bc7502d180ade56114e1056f2b40b5082b708da4051c751b1a200000000820bb42445890b7,
    0x163443460435b1a21a2221a58d10d420e8ac688688873eec4423182a4b1a2234417e58ca0e220bf295188d028ef1d08a6602b8aa161c28195c7502d180ae2a8c88ca06572b08a7082b495a05a8415a0b502d091c751b1a200000020060bb42446890b7,
    0x1ad44c88795632827083a4b1a21a301d21ae208c61038d6a029c081d634446882fdb1941c2817eb88529981295c5416a1094b1d2134442ca08d0da119911b1a200000000820bb56948090b7,
    0x8ad42c4478e456a16223c615331a841a158d10d110e8cd89885a069b632838882ffb1a22321179b885319092c1c5416a109771d2134602cb14c0940d42cdb1a200000000820bb56a0889037,
    0x115a85a80f348ad42d407992b2844c82fa951622609a21b1310b40d4ec6888d105f562644681344a63423281a9c6852e2212e9c5416a109751d2134602cd8e909a301660b54204a5c4d1b1a200000020060bb56a0889077,
    0x11b0346306488d81a3183234688ca81991caca11940bda568870845ed632838502f6b1a2232117b46852e10930235418ca09811521b50830601572c11a25ab1a200000000820bb58a0907037,
    0x163443508442b1a21a3021e58d10d1110eec6888d106ad6344445834e95305c4095dd8d111160cadc35029885dd598842832b9b1a2234418cd50b10344f0ea8c881a275f622c46812c804582229cad1b1a200000000823222e445880b7,
    0x2c6886a108876344346043db1a21a2221cd8d111320d52c68888b069f2a60b8112b795a05c051604a990e204aa6a3188c845876344468831ab1a22264187d8d111160c2ec4c18c22597634444433061744880dd8a9b1a200000000823222e447060b7,
    0x163443508445b1a21a3021f58d10d1110dec68888b06a16344444334a54c0c46898f442b2a304cb2a85885a07836344445830cb1a2222198456a111a20b3eb5088d105992845b8813021434a065ca8eb1a200000000823222e44708037,
    0x2c6886a1088d6344346043fb1a21a2221b58d111160d46c68888866972a60b8502b895305c2115b4ad10e108ab2b3108d0256b6344468831bb1a2222c186d50b10b40f0ab5088d1059b5a8446812cb94329c40964896300a69cb51b1a200000020063222e447080b7,
    0x58d10d421112c68868c088163443444438b1a222641aad8d111160d4ac68888866992a60b8502ba95321c4415558d11110cc72c68889906216344445830eb1a22221984d4e111a20c1ec4c18ca059f282d38422c906c4a00d988db1a200000000823222e4470a037,
    0x2c6886a1088f63443460441b1a21a2221d58d111a20d5ec68888b06a76344444334d54c0d46418e58d111160cb2c688888663b542c40d13c5b1a22221985571030a60ec2c4588d02593634446423020c5821654a8bb1a200000000823222e44788037
  ]

private def certLLRLRL : BTree := .node 18 certLLRLRLL certLLRLRLR

set_option maxRecDepth 4096 in
private def certLLRLRRL : BTree :=
  .leaf [
    0x2c68871108a36344350844eb1a21a30226d8d10d111122c68889906b96344444335854c0e32818eba6211064aaab31088325756344444331eaa1623441e058d11110cc46a8c88d10761634444433030d0b4165290bb1a200000000823233048609037,
    0x2c68871108a56344350844fb1a21a3022658d10d111126c6888d106bf634444c835db1a222219acca9830b40afa5681853058b2a6446502aba8c6220c962d8d11110cc7ec6888d1062d634444c8314b1a22221989589830b40b42c68888b060f634444433041502630d2a5cb1a200000000823233048787037,
    0x2c68871108a763443508450b1a21a30225d8d10d11112ac68889906bd6344445835bb1a222219ad4a9831320afd53038d1063ee988460a2abacc4232815fd66211828afac688899062b63444458313aa1623441e256a111a20b46b5088c845a163444458305b194232118206cd1a2089ad4b1a200000020063233048789057,
    0x2a70885306c553844283360b1a2222c1b158d11110cd82c68888b065d4b8844c1308aa16222c1d3d50b11160e96c688888662f6328468130815c48405c68db1a200000000823274244689037,
    0xa9c2214c1b1d4e110a0cd86c68888b06c763444443361b1a2222c197d8d11110ccb65688518258f4b8844c1309a998234418c550b11160eaaa85888b075163284681309b1a223409830a5e14189c751b1a2000000200632742446890b7,
    0xa9c222641b4d4e111160da2a70888866cf634444c8366b1a2222c1b2d8d11110cd92c68889906636344444333085d42321177d2e211940c6e97108c84635542c44c83adb1a2222c18c550b11320eaec6508ca062763284642312b1a2232118386ce1a02a9ad4b1a200000020063274648789057,
    0x58d10d42118ec68868c08bd63443444456b1a2222c1b5ca982e204c4654c170a06112b4438882e174c40c419da58d11110cc82b842853076d542c40d13c20e0a14a8c6d1b1a2000000008232c2e445880b7,
    0x163443508462b1a21a3022fd8d10d11115ec68189906db6344445836c95305c08987ca990e204c2e568870845b76340c40b322b1a06328189589831844b7ec4c88d025bb634446423090a862cc5ab11b1a2000000008232c2e4458a097,
    0xb1a21a8423258d10d181182c68868888ab6344445836eb1a222219b52a606a320f0254c170a0618e98838813bbb1a22221990d70850a60ecea85881a2789610d46422b016048c05ca8bb1a2000000008232c2e44788037,
    0x163443508465b1a21a30230d8d10d111152c68888b06df2b4438422e295305c28186aa606a320f0dd31071027756260c6422e3ae10a14c1dad89831908b72c6888d106276344464230a9422dc441648ae5014c6c6d1b1a2000000200632c2e44788097,
    0x254c84e108bb6344346045db1a21a2222c4ad02e220ba6568870845c92a60b85031695321c441874ad10e140b7ac4c18ca05d36264460a2e4b1a0634418b589911a20b7ac6888ca061d610d46422af050a14ad950bb1a2000000008232c2e4c60a037,
    0x254c14e108b96344346045cb1a21a2222ccad02e220ba2568170845cf2a60b85031495a05c281704a990e220c42c4c88ca05d16264460a2e7b1a0632818858d111a20c52c4c88d105c1610d46422b104394369426ab1a2000000008232c2e4c787037,
    0x2c6886a108cd6344346045bb1a21a2222d4ad10e140b9a568870845cb2a60b88831554c0d4641e2ba620e204ee6c4c18ca05cd6260c6422e5ae10a3409dcd8d111a20c56a858899078b610d46502b2b10663441640aa514c05c48bb1a2000000200632c2e4c788057,
    0xb1a21a30234d8d10d1111a1ca0a85306c4e521445836235460c6123bd8d11110cc8eb88888b07516344468131708382c45c751b1a2000000008232c4c44588097,
    0x58d10d1811aac68868888cee50542983637282a14c1b0b94851160d8dca4288b06c32b4428c12f1b1a2222199258d111a20c62b88888b074f6308c4c8309b1a063441848aa56c046c8d1b1a2000000200632c4c44788097,
    0x2c6886a108db6344346046cb1a21a22235b94151320da5ca0a89826cee52144c83667290a2609b24aca11940bf256508c845f763444458326b1a22221992d4e111940c62b88889827576308c68131ab1a063409890b01643aab90ab1a2000000200632c504860a097,
    0x95305c052384a990c4451c2c68165408e163443444470953063051944a9910344ca254c181946352b40c2832eb9532230898d4ad111160baec681853065163444443328b1306065175d8d030a0cc6ac4c88c225d76344445831a10d4450d2919b1a2000000008232d30486060b7,
    0x16344388847595305a8423958d10d1811cac68868888df2a60c4c832995306205993aa6071940f05d310883277d63444458329b1a22221993d70851304efaa8588d10783610d440b2b311d4c505290bb1a2000000008232d3048609037
  ]

set_option maxRecDepth 4096 in
private def certLLRLRRR : BTree :=
  .leaf [
    0xb1a21c4423b4a982d4211cec68868c08e76344344446e953062641954ad11110cbb254c189906372a60c40b31974c4222c1dfcad11110cbaac68888b06556260c40b2ecae10a2641dfd8983102cbaac68888b063763444443319b1846340982070ba5009d911b1a2000000200632d30486090b7,
    0x95321c4423a58d10d4211d2c68868c08e363443444471728463441d1394231a04e89d3028d1077ae98146813bd74c422641deba6211304ef63151899074518a8c4c13a2ae10a2641ded70851304ef6b8508d1077b5c2846813bdb1846344182d8c231a04c14586871029bb11b1a2000008020632d30486890b7,
    0xc8b1340c41264589a2220e58d111a20e56b888899083f63444458371ae2222641f658d111160cd933284c887b9542c46113b3ae2223281e2551911844edec4588d025a7626446812d501aa58a54711b1a20000000082331424458a097,
    0x1912a8c14830c1b1440b41cb1a223441cb571111321082c68888b06e75c4444c83efb1a2222c19dd8d11110ccd6a8588ca077d546446113bcae2223089e0d88b11a20b6ac4c88d025b36344468131d0ec440654a99b1a200000000823314244786097,
    0xb1a21a8423bb065458890618362284682563444688397b1a222641bad8d111320d02c6888886678d19416223daaa1623441db551911a20ecab8888d027856344464231e103a4545a919b1a200000000823314648606097,
    0x2c68868c091081ae050b48b959414641c6d8d111160de9ca8170a094e6a8c1702375ae02a3281e9550871160f32b8888ca07854b88428330814285c054ad1b1a200000000823314c44588097,
    0x58d10d1812251163419892b2b2828c838cb1a2222c1bdb9502e1412c5ca8170a094d2b4428c833c95a2146099958ca11a20c96a84388b07a54b884283309060b98cac8d1b1a200000000823314c445880b7,
    0xb1a21a3024558d10d1111eac68889907096344445837c8ea0632825b39502e1412b9d88851907d92b4428c1333ae10a3281eb570151940f3e951888865bb620cc4c12e700c728a8a8d1b1a200000000823314c445890b7,
    0x58d10d18122ec68868888f763444688399ae20626421458d111160df5ca8170a0958ec2828c841f959414609b8570151940f3a971088166232a2c270136d14285c054ad1b1a200000000823314c4458a097,
    0x1035c223493481ae111a49976045464215d8d11110cdddca8170a0964a98c071133caa10e22c1e450d190264c8e971085306171854911a3a019062dc548cab1a200000000823314c44608037,
    0x206b8546126d116309c29312b2828c838e7604546421139502e14128153182e206815c0546503d3ae02a3281e352e210a60c36971085306192a2c270836b8852d18c19606e2a40a548d1b1a200000020063314c44608097,
    0x40d7118c24e222c68385265d811519085aec08a8c842172a05c28259b9502e14127dd88851907e2a97017103f0a1a3214c193550871160f429710853061d622c44c82e3acc0a16815a8b8d158c8c8d1b1a200000020063314c446080b7,
    0x206b81c29225035c0e149156344445837e959414609bc39502e1412a8d5182e0472f5c0546503d0aa10e22c1e358d111908c8e97108d1061f2a0ca70136b19842dc5c88bb1a200000000823314c44708037,
    0x16344346048c4458d464248d8d111160dfe565051826f2e540b8504ab72a05c282514ad10a320cfe5688518266b63284688326aa10e22c1e9d70151940f2297108d106216308c688322a8c0e2641618a8d01d4cc8d1b1a200000020063314c447080b7,
    0xb1a21a30246d8d10d1111e6c6888d107355c40c4c8426b1a2222c1c039502e1412923a818c22944a98c270133aaa10e20c9e5d2e21102cc66c45889905d3598144432bb023a50a5c899b1a200000000823314c44786097,
    0xb1a21a30247206b8c429241d811519085963444458381b1a222219bc39502e1412d1ca8170a09512b4428c833daa10e22c1e3d8d111908c9297108990635620cc4c12e30e0b90c6c88bb1a200000000823314c44788037,
    0x16344346048f40d71a84246d8d111a20e6ec68888b0704ec08a8c842372a05c28254b9502e141286568851826695421c4583cdae02a3281e3d2e211320c6eb8888ca078363284681322b1a0634418e0aa564045c8d1b1a200000020063314c44788097,
    0x163443460490b1a21a2223c3b022a321096c68888b0707634444433798ea0632825cb9502e1412bdd88851907dd5c0546503caae10a3089e3d2a311a04baec41989825c9632846813210ec423051a8bb1a200000000823314c44789037
  ]

private def certLLRLRR : BTree := .node 18 certLLRLRRL certLLRLRRR

private def certLLRLR : BTree := .node 36 certLLRLRL certLLRLRR

private def certLLRL : BTree := .node 71 certLLRLL certLLRLR

set_option maxRecDepth 4096 in
private def certLLRRLLL : BTree :=
  .leaf [
    0x2c68868c09076344344447e959414641c8caca0a320e1e3a818d0294c6a8c0711371aa10e2609e7d51911a20ecaa8c88d107636260c6812d2016668a5c4e1b1a200000000823314c48606097,
    0x58d10d181212c68868888ff2b2828c8390b1a222641c2c75031a052ea3a818d0294f2b4428c834095a2146419bd50171304f5a951880b45b95181c0532c100aa98acc4e1b1a200000000823314c486060b7,
    0x222c61989212c68868888fb2b2828c8385959414609bdc75031a212f0d4e00e2283f5405c4c13ceae10a3409e6551911a20edaa8c88d107692a0ca70136a016b60a5950bb1a200000000823314c48609037,
    0x163443460485b1a21a2223e58d111320e1a565051826f91d40c6884bd8ea06340a564ad10a320ce25688518266d5c2146883d8ae10a3409e7551911a20ed6a8c88d10767622c44c82e4b130634416b8b0d15868a911b1a200000020063314c486090b7,
    0x58d10d18121ab88188869092b2828c838fb1a222641c3caca0a304dea3a818d1097f2b2828c837535460b881b8550171304f4a951881325c3620cc4c12e215181c0cc4cdb1a200000000823314c4860a037,
    0xb1a21a30243d7103110d20e56505190725634444c8388959414609bec75031a052ba565051906e52b2828c1371ae10a3409e7d51911a20ee2a8c88d1076f2a2c270836cb130634416c8bac640a5a8d1b1a200000020063314c4860a097,
    0xb1a21a30240d7103110d1fdd8115182861634444c8389959414609bf475031a212ee3a818d10954a98c2708334aa02e2609e3d2a310264baac41989825cb5181c0992c4043b6409a25eb1a200000000823314c48787037,
    0x163443460482ae206221a3f4aca0a320e4ec6888990714ec08a8c142f8ea06344255c75031a05296568851826735c2146813caaa3223441ded51911a20ef2c45889825d16260c6882d6b130634416a8a83844a5c499b1a200000020063314c48787097,
    0x2c68868c090088b1c65047fb1a222641c5caca0a320dfdd811518285d1d40c6884be8ea06340a56cad10a304ceab8428d1079b5c2146813cbaa3223441dfd51911a04efac41989905cd622c44c82e7b130634096c0a9d16085948bb1a200000020063314c48789057,
    0x58d10d421262b88188b09175c40c44348db1a223441ce58d111320e3dca8171029751d40c6814b1354623089b9d50871304f3a97108434615598142132b6013a60a5a519b1a200000000823315048606097,
    0xb1a21a8424cd8d10d181256c6886888923634444c8390b1a222219c6475031a21305ca81711097e6a704611420aa02e2609e7d70851a04f4a951888325bf6328464232711562b05390ab1a200000000823315048609037,
    0x2c6886a1093563443460496b1a21a22249caca0e220e72c68889907236344444338d72a05c44260b9502e2212f25650711072e6a8c4611374aa10e2609eb58d111908c96971088b0625620cc60a2ec1414e20cab0bb1a20000000082331504860a037,
    0x58d10d42126ec68868c092f63443444492b1a223441ced8d111320e4a56507084732e540b8884bd72a05c40a5b1aa311940dda5650708472b5421c4c83d8ae02a3409eb52e211160c4eb8888d0278963284642328b1a0634098f8b01683a8b90ab1a20000002006331504860a097,
    0x58d10d4212751163662093888b1b11149a76045c44219d8d111160e39d8117102862e540b8884c272a05c40a5baa6311a20cfd53188d1067d432a42d0326aa10e2641ead2e211320c5230a985a0745622c46882ecacc0a26415f0911ac0aca50bb1a20000002006331504868a057,
    0xb1a21a8424f222c6d42126d11636a029376344468839e76045c442193b022e2050c9ca817110970e540b8814b854c623441a0aa6311a04d06b80a8d107af5c0546813d7a5c4226418ad2e211304c56c6118d106556308c68132aacc0a26415fd66051304afc4b62643053951b1a20000080206331504868a097,
    0xb1a21a8424e58d10d181251116370a0927634444c839395941c281cdcaca0e108e69ca81711097ce540b8814b995941c441cc4aca0e108e5aa84389907af63444650326ae02a3409ead2e211a20c5ac6508ca06556308c681328a8c0e3441628b51118aca4ccb1a20000002006331504870a057,
    0x2d4a1c051ec96ac0a10cf6cd4e04e0255aa52c42982ee56321988154295910a60bb4c75031065da999438423dd4cd814219ee570a11940f763a5088b07b91d4444583dbae2223089eccaca0d420aba56886a1055ae1a818832ee04576109aaa1b1a2000000008233642447060b7,
    0xb1a21a3025858d10d11128dd80a66205cae505429836e31d40b42176d8ca11a20e56c6888c846695c284650403aa162308a1ed51911844f82c458710269f2b40b5082c200d2d509c711b1a2000000008233b42445890b7
  ]

set_option maxRecDepth 4096 in
private def certLLRRLLR : BTree :=
  .leaf [
    0xb1a21a30258d8d10d111289ca0a85306db4a8c3881373b19423211b858ca11a20d9ea8588ca0883542c465043e8ea0622c1efd8d111908cb6c6508d106ab2a60b5012b614a2c0b1c6a9b1a2000000008233b42446860b7,
    0xb1a21a3025958d10d111281584346306416344444339fa5461c409ba58d111908ccaa8588ca0877542c4650436b19423211b0551911940f92a8c88ca07c36328468134a1624c085c68db1a2000000008233b4244689037,
    0x1634434604b3b1a21a2224fb94150a60dbdd80a66205c4ec4433102aca5461c441bb52a30e204dd6c6508d106d1542c465043faa16232821e551911940f8aa8c88ca07bf6328468134c95a05a841600b60c5089c751b1a2000000200633b42446890b7,
    0x1634434604b4b1a21a22250b94150a60db1d84262225c54a703881420b1a22321199d50b119410eaa8588ca086f63284642361a9c22344198475031160f92c6508d106a96328468134b15a21d10c68db1a2000000008233b424468a037,
    0x1634434604b5ae222205a51bb014cc40b8dca0a85306d7634444433a0b19423441cb58d111908cd6a8588c228875c2846113f58ea0622c1f1d88b0e204d52c6508d0269b2b40b5082c30258cd05a68cb1a2000000008233b4244789037,
    0xb1a21a3025758d10d111295d8426a025d0a56446882edb1a2232819cd8ca11908dc6b8508d1081b542c465044fae2223211f4588b0e220d4a54c16a025696344468132b05561111c519b1a2000000008233b424c6060b7,
    0x1634434604afb1a21a222523b084d404ba5ca428d026dca56446882eeb1a2232819d58d111908cdaa8588c228935c28464240aae2223441f5588b0e220d32c6508d0269d2a60b5082b90152d0acc50bb1a2000000008233b424c60a037,
    0xb1a21a3025558d10d11129d580b4e026414a8c3888370b1a2232119bd50b11a05136a8588d0289563284642362aa3223441f4d8d111940cbac6508d026a0a981851931e06c81a0d225db1a2000000008233b424c687037,
    0x1634434604abb1a21a22253394851a04db158c86a1055363284650372a5461c441b8d8ca11a20da6a8588d108a1542c468144eb1a22328197d51911a20fa2c6508d026a52a60b5082b895305a8415b8a883588ec499b1a2000000200633b424c6870b7,
    0x2c68868c0953634434444a87290a3441b7b94851a04db558c86a0255563444650338a5381c4420fd50b11a2112ec6508ca06c7542c4688448a9c22344198c75031a04fa6c6508d106a36328468134f95305a8095d06a021d8cc48db1a2000000200633b424c68a057,
    0x1634434604adb1a21a222562b0869c20c89ca428d026d763284650373b1a2232119dd50b1190914ab8508c848175c4446503e9b1161c409aad8ca11a04d4e54c16a1056b6344468832c06c81a0d225db1a2000000008233b424c787037,
    0x1634435084c0ae22222c25ad7111110d2c158438982653634444433a135c4222c154d8ca11a20e5ec6888ca067b6344464233caa16234421cd70a11a04ff2a8c88d107c76328464235811d60a05290bb1a2000000008233b4648609037,
    0xb1a21a84260d8d10d1812e6c688688896cac05c0ca3287610a16117652a30e044e5ac6508ca06e96344464233eaa162340a23d50b11a05116c6508c846c91d40c4c83e6b1a2232819858ca11a04d7ec6508c846b4a981c09931f06581a0d225cb1a2000000008233b4648787037,
    0x1634435084c2b1a21a3025c58d10d1112dd58438990655634444583a27602a2609761ae211a20aaec6508d107316344465033fa5461c089cbd50b11a2111ac6508ca06cb542c4688442aa3223441f3d51911a04f9ac6508ca06b76328464235995a0634096286c8d102a9ad4b1a2000000200633b4648789057,
    0x1634435084bfb1a21a3025dd8d10d1112e9580b8c146526a8c42d02aca8c61c4419a58ca11940dd6c6888c84681542c468144cae142321206455831940fa6c6508c846b8a981c29831d06c81a0d225db1a2000000008233b464c687037,
    0x1634435084beb1a21a3025ed8d10d1112f1580b8ca0654ac21c68832856322340955d8ca11a20ddac6888ca06834a8c3888395aa162328229d8ca11940d9aa8588c228a363444688331aa3223409f558ca11940d7ac6508c146bb2a60c6882bf9530634095f0aa80e1ac94a3b1a2000000200633b464c788057,
    0x8d81b444383b1a2222c1d195606d110d10d7102a307e66b8815183f2a0b51c2117fd6842e1410b9c3422e207ed1d2144433f4025ad8a99911b1a2000000008233b56948090b7,
    0x2a50ca621c00ad181464bccd5180634878d0b0850b2f3a6342340a054a5305380e01434306268791d21468840a1660dd05a8a9b1a2000000008233b5694986077
  ]

private def certLLRRLL : BTree := .node 18 certLLRRLLL certLLRRLLR

set_option maxRecDepth 4096 in
private def certLLRRLRL : BTree :=
  .leaf [
    0x42b31c2121797444e140bd8d8d046306c26c682318360a0b51c2117b56842e1410be334246066c319a12303360085ad85198a1b1a2000000008233b56949860b7,
    0xb8ac6424c52e889c08979b56031908d10d518463086e6a8c2318436b1a223211a156842e04508eb4217022844a1a1b31043a02c2e06ca88db1a2000000008233b569498a037,
    0xa943898271f2a2c14e03454ec063409799aa308c610fcd518463087d626446812f2a63423442064a5305380e0a529829c06f4a1a1b3104418e90a3442058b5c404a546d1b1a2000000200633b569498a077,
    0x11b0368c06f2856634214212ac0da301a1d8d11110ce90d7106a10801416a380a2fdb1a223211a1b80d5190931943434e108711d2144583fd185a90ad430bb1a2000000008233b56a0889037,
    0x152866340dfca94331a06f65d8132a02f415331a841a19ae20d421006829c7110690cca128c82f2a63423281fdca5311304e4143434e108811d2144583ff8e90a22c1ff0d440dca5c551b1a2000000200633b56a0889077,
    0x42b31a84216a3606d420e32529889907292a2c44c134735c41a84201589911a20bdec4c88d105e9616838812f5a62623442223a14313210b652988990718a1a1a7084448e90a2642010b460f56d428cb1a2000000200633b56a0909057,
    0xa943899072454a1c4c1392951622641a44a8b11304d20d5186a108a06a8c35014504650e2641a4232871304d2297108d106cd4b88468136694a622641c94a5311304e4943436a108a0a1a1b5014507290a3441b3394851a04d98485d408b146d1b1a2000008020633b56a098a077,
    0x8d81b22238146c0d9111bf4ad10a320bd8bb0268425e66b8818c23f56a50540597ad6842e2210c1c34231067f91521c41943d0254e86d1911b1a2000000008233b58988860b7,
    0x274c8c2285813a6461142b9594138417b17604d180bdac6508c847466a8c28c1443b1a223211a356842e2050b2b42171028571521c41944301d2eb08a90ab1a2000000008233b589888a037,
    0x8d81b85039346c0dc089c8caca09c20bdcbb0270225fa6c6828c8365363414641b2332849980bdec2d071025fb4c4c468844fb1161c441c9d88b0e204e46334250b06cb19a128583648a90e3282278b4870591a25ab1a2000000200633b58989870b7,
    0x11b0366206f054a196a037846c0d9881bb8aca91a04bc8545c8c84685416a38112f2a0a71c051a146454e10931d434350b08731521c4c843900c76c09a25ab1a2000000008233b58a0907037,
    0x11b03711073c8d81b88839d46c0dc409cecaca11a20c0254588ca06932a2c464234935461c442299aa30e20514ec2d07110601614c3850349b0a61c211a4d31311a2114e98988d028a7622c388839eb1161c441ced88b0e204e75434371108a6a1a1b8814538a90e344229c54871a0514c3715220acb48cb1a2000008020633b58a098a077,
    0x46c0d9111c495286c150e26568889905fe9d80c05a2ff35c42065201d89911a04bfda94184265ff4c684611403b1161c441c4ca530d404e25c34285068071d21445840306214a0ea919b1a2000000008233b5a988860b7,
    0x4e98e045094274c70228482a6644c83426a88622c1a158ca11908e90d7108990808c8b138422feb1a223211a3d6842e205096b42171028491d2144584040c69686522ccb1a2000000008233b5a98889037,
    0x11b0368c071654a1b81138595941a8417d17604d180bea56506a025f06b8844c840635c42264202d8d111a20d26c4c88c845fd4c68465040794a61a841c5d88b0e204e15c3428d1080f1d2144584068e90a22c202890d204a9b4d1b1a2000000200633b5a988890b7,
    0x274c684284c8566381142915a3226417915446e108d0cd51885a0876d0b0c4582f2a0a71c051a1ba142d40509ab4217102852a1a1c29843b1ac0960d185db1a2000000008233b5a98987037,
    0x54a1b46038a46c0dc089c3b56031a20d213b018c145fa6c6844c8368363422641b3d8d111940d22c4c88c845fb4c68465040d94a61a841c5588b0e204e1e334288b06d119a144583678e90a3442068654a046ec4a9b1a2000000200633b5a989870b7,
    0x11b0371107108d81b8813882e889c4417b97444e204bdcd8d089906d26c6844c136964589a8417bb22c4d404bde97108d106d34b884681369b1161c441c4588b0e204e22334289906d319a144c13697290a3441b4b94851a04da4398d230b138d1b1a2000008020633b5a989880b7
  ]

set_option maxRecDepth 4096 in
private def certLLRRLRR : BTree :=
  .leaf [
    0x2c68868c098b634434444c47290a14c1a9bb0a0cc40b70d6a02a0676363444688399ae206305211c74151160feaa8c88c228792b08b5082dd02c85865ab11b1a200000000823404c4458a097,
    0x58d10d18131ac6886888986e521429834e8e90a20ca071ad40d420ee6c6888d10735634446423798e82a22c1fbd5191184510a56116a105bd6260b88134e035a5605c6a1b1a200000000823404c44786097,
    0x394151940e01ca0a8c84706a521b88135356161a841872b0b0d420c32b8818ca085d6344464237c8a82e321228d5191184512254196a106216260b88134d02c3188ca4e9b1a200000000823404c4c6060b7,
    0x1ca0a8ca06f4e505464237e3538018d1e158d111940dfac6888c846f51d05468140c7282a3409b1571111a21032c6888d106c4a91183133c20357a505a50bb1a200000000823404c4c608037,
    0x7282a3281c1394151908e05ca428d026aaac2c350830d56161a84185d8d111940dfec6888c846f6e50546883668e82a340a05d8d111a20d8eb8888d028152a0cb50830fb1a063409aa0af4340a8c6d1b1a200000020063404c4c6080b7,
    0x1ca0a8ca06fb1d21464242f56161a84184ab0b0d420c22b8818ca085f6344464237d8a82e32122755191194113a54196a026132a0cb50130804576031a50bb1a200000000823404c4c60a037,
    0xb1a21a84263d71031161316b881888698ce52144c135c8e90a260a079ad411160ef2c6888d107395c40c65042cb1a223211c6474151305022a8c88d108776260b80a35601d660a52519b1a200000000823405048606097,
    0x7282a3409c7b94151844e423a428c14860a521b811357353821611e0d71031a210c2c6888ca07216344464238f8a82e305226d51911a21135522385067836260b85035703452e0d135ab1a20000000082340504c687037,
    0x394151a20e49ca0a8ca0726e505460a3917290a3051afab0b11a20c6d58588d1063563444688393b1a223281c958d111908e45ca0a8ca06d31d05460a40db1a223441b4d7111190903654198ca06372a0cc65031ab1a063211af89082e8aea50bb1a20000002006340504c68a057,
    0x889d2e049869d80c4c12f84e504b811d21ad405380fdda1290d425f0d0b088ca3a4a62623441fbb84545a80fde334231849871d0544c83f717311c0516a9b1a200000000823405694906097,
    0x23446d420df13b0189905f45511b50834235a80a701fc9ad405380fe2845c8d105f561683888342a62623441fd384545a80fe5c22a2d407f16264388837c8e82a2641fd0715405859711b1a20000002006340569490a097,
    0x22274c61262272825c08e8cd4e009c2890d0b088ca3a3a6342340a24284561385122334231849891505c6814480142e06ca8a9b1a200000000823405694986077,
    0x8d11b88837d4ec0634417b1b1308b80d8cd89845c06c5422e46882f6a6342344227464548b80d8e322a45c06c56264388837d8a82e3442270ad440466cad1b1a20000002006340569498a077,
    0x852e35084274688da841c2276031320be6529885a07292a64350134635a82264204342531a20be6c6888ca072961683881346a6262344204384551a21022b501711084f626438883848e82a2642040ae8b03851499b1a2000000200634056a0907097,
    0x4688da841c323446d404e1a565089906012b4435082f995a21a8097c9ad411321024d6a08982813622c4688300b0a61c4417cd8530e204be698988d108134c4c4681409708aa344204b84551a05026c4c8711070d626438813868e82a264204c741513050245715428859711b1a2000008020634056a090a097,
    0x214b8e2210a90a5c71108505d8138882f44ec0634417a9a9c11321135912a6a105e8d094c4c82f5a6342344226a84571321136b50171108555a80b8884288a82e34422689a5206acc499b1a2000000200634056a0987077,
    0x4688d8509cd214b8c1890c53b0188325fb2b2833022f835381a80a24d08b91844bf5a82962145f14c684611442508ad888a24d8990e204e6ab50170848631505c41944202a36a0ca919b1a200000000823405a988860b7,
    0x852e38504324688dc441cc97604e140be93b018ca05fe6a70350844b35381a8422550538e140bea845c8ca05ff4c684650451508ada84225a8456d42112ab50170a0865626438883998a82e3282288b502c56ca8a1b1a200000020063405a989870b7
  ]

private def certLLRRLR : BTree := .node 18 certLLRRLRL certLLRRLRR

private def certLLRRL : BTree := .node 36 certLLRRLL certLLRRLR

set_option maxRecDepth 4096 in
private def certLLRRRLL : BTree :=
  .leaf [
    0x11a236a107365415c68838e2a0ae3441c6b56031320d22565070a05f52b4446422ff35381c2822935052e140be5982a8d025fd4c684688447508adc4422656a02e1410cec4c870227391505c4c84468a82e2642228b2a2028ca719b1a200000020063405a9c9070b7,
    0xb1a21a22264545c09c212f2a2e04e1097f542c44c14acaa162260a53d4e10e2052daa8c88d02962e115171036b5418cb5019038294e140db5d84264445c4e521421336a16220385a751b1a20000000082340748080a097,
    0x14c6846814ca31d40c6816354630a3212f6a3185182975533035084bda9981a80a5d551911a212f6a8c88d02974e035331036f701a99881b7386846340dbdc34231a06dce505465036f7282a3281b70ac10a568c8d1b1a2000000200634074809880b7,
    0xaa322321265d45c09c052baa2e04e0294d533035014aea9981a80a5354e10e221306a8c88d10983622c35083a0b1161a841cfd68c0d4050d1c14a70a06d8e505465036c1a90a891988bb1a20000000082340748098a037,
    0x1634434604cbae222221a64545c09c052dea318518296b518c28c14b2aa162264256d50b113212aaa8c88d10945538438814a15488e3441913a6051908b9dd84288b05d8ac05c41932715b202654561b1a20000000082340748c886097,
    0x2c68868c09994a8c28c14cb35c42344153545c09c2130aa3185190985518c28c14c0aa162264255d50b11321296a8c88d10957546446884a57488a2641743a6051a20ba2c6888d107455c444688435b1a223441d08a8634266c711b1a20000002006340748c888097,
    0x1634434604caa9c21c21264545c09c0528ea31851909415170270149fa9981a80a57d4cc0d4052a2a8c88d10973538438884b47418a161171aa4470a0cc85d10a8ca05c8ac05c60a3281603220d146bb1a20000000082340748c987037,
    0x2c68868c09934a7027014c835c42344153d4630a3212e2a2e04e10967517027084b0a9981a84254d4cc0d421292a8c88d1097d546446814bb7418a1681733a0c50b40b95d3028d105d2ac21c68832a5610e3441948b44443a5a68cb1a20000002006340748c988057,
    0x9422e1419d2ca8330a60e9654c188b074b2b4444433a5b022e1419d2d88330a60e96c4c188b074b634444433a508382265cb51b1a2000000008259d2e44588097,
    0x9414e2059d64a4271320ea6521a88b074d2a60c4193ac953222609d4cad11110ce9ac05388167596109c4c83a9b086a22c1d3589831064eb2c4c88982753634444433a6083a2a65d911b1a2000000008259d2e4458a097,
    0x3a2230a60c5dd81185a062eec40c6503177622234418bd62230a60c5eb81185a062f5c40c650317ae22234418b8c83a1a874751b1a2000000200659d2e44608097,
    0x4a1170a0ce9e541985307552a0cc2833a89530622c1d54a983110cea25688888674f6045c2833a7b106614c1d5588330a0cea2c4c188b07556260c4433a8b1a222219d38c85822a6c6d1b1a2000000200659d2e44788097,
    0x1d08c8990630e84644c13187508626418c3a8431304c61d5018d10630ea80c6813187622234418c3b1111a04c62b08c8990631584644c1318ad08626418c568431304c62b5018d106315a80c681318ae22234418c571111a04c604533098a6e6a1b1a2000008020659d2e50788097,
    0x4a0a71160eb650538886757290d44c83ad9486a2059d5ca9831320eb654c188167572b4444583ad95a222219d5d80a71160eb6c0538886757610d44c83adb086a2059d5d89831320eb6c4c18816757634444583adb1a222219d58c45619aab90ab1a2000000200659d324860a097,
    0x9414e02d1d74a0b5084ceba52138d0275d290d44c83ae953060651d74ad030a0ceba54c88c2275d2b4444583aeb014e02d1d7580b5084cebac2138d0275d610d44c83aeb13060651d758d030a0cebac4c88c2275d634444583ae042b484d3919b1a2000000008259e30486060b7,
    0xb1a2234422458d11110d0eac6888d10815634444583f6b1a223441f458d111160f7ec68888867b359884283310aa16206896ed51910344b2ec6508d10757622c46813a90cd86009cad1b1a200000000825a22e445880b7,
    0x163444688449b1a22221a1c58d111321002c68888b07ef634444583e0b1a222219ef58d111320f6ea3188c845bd634444c83b9b1a2222c1d9d8d111160ebea7088c84595634446883ae043c0c69d8a9b1a200000000825a22e447060b7,
    0x58d111a2112ac688888686d634444583f8b1a222219f958d111160f86b3108d02619634444583b4b1a222219d8d51910b40b32c6508d10759634446423a502b4a065ca8eb1a200000000825a22e44708037
  ]

set_option maxRecDepth 4096 in
private def certLLRRRLR : BTree :=
  .leaf [
    0x16344468844bb1a22221a1bd8d111160fe6c68888867e7634444583e2953063211efcad111908f66b3108d0261d634444583b5aa16216816e551910b40b36a7018990597632846883adb19423409d3088b04271cb51b1a200000020065a22e447080b7,
    0x16344468844cb1a22221a1cd8d111321006c68888b07f5634444433f4b1a2222c1f1d8d111320f72c6888886781634444c83bab1a2222c1db58d11110cecac68888b0761634446423a60e0c34a9988db1a200000000825a22e4470a037,
    0x16344468844db1a22221a1dd8d111a2102ec68888b07f7634444433f5b1a223441f4d8d111160f92c6888886783542c40d12dfae142068985551910b40b3ec4588d02759634446423a70ab95805468db1a200000000825a22e44788037,
    0xb1a2234422758d111161106c68888868796344468840cb1a222219fe4a9831a20fa6c68888b07b55988429830fb1a222219e1570a10b08c46c4588d1074d634446423a80ea95005c4cdb1a200000000825a22e50608037,
    0x16344468844fb1a2222c22058d11110d0f6c6888990805634444433fdb1a2222c1f2ca9911a20f72a3188ca05b7634444433c3b1a222641ddd8d11110cedea7088ca059d634446423a91509056d226bb1a200000000825a22e50707037,
    0x163444688450b1a2222c21fd8d11110d0fac68888b07ff634444433fe953063211f24ad111908f6ab3108d1061b5988468130bb1a2222c1dc550b11320b86a701898259f634446503aab19423409d48d4382665c48db1a200000020065a22e50708057,
    0xb1a22344228d8d11116111ec68888868856344468840db1a22264203d8d11110d00ec6888d107d5634444c83e6b1a2222c1eed66211064c5ac6888886789542c40d12ebae14216118cd51910b40b42c4588c2275d634446423ab011a456d290bb1a200000000825a2324860a037,
    0x2c6888d108a563444458444b1a22221a21d8d111321022c68888868092a60c6883e395a063281f2d46311844b82c688888678b634444c83beb1a222219de589831a20ec2a70188b059d634446423ac0d096305225db1a200000000825a23248707037,
    0x163444688453b1a2222c22358d11110d116c688899081363444458406b1a22221a02d8d111320f9e54c18c847cd2b4446423ddacc4232818ad66211828c52c688899077f634444583bdaa162264175551911320b46a7018d025a1634446503adb19423211d706541610d28cdb1a200000020065a2324870a057,
    0x16344468846eb1a22221a2a58d11116104a54c18ca086d2b4446423f2b1a222219e3570850a60c32c6888c847636308c6883a914288525c751b1a200000000825ac2e44588097,
    0x58d111a211bec68888868ab6344445841395306340a244a98319410de56888d108152b4446423f3b1a222219e3d70850a60c3aa85881a25b9620cc6813ab070835a8c6d1b1a200000000825ac2e445880b7,
    0x58d111a211c2c68188168af6340c4c8415b1a2222c20a4a983184510e54c88d0287b2b4446423f4b1a062059e4d89831844f16c4c88d02787634446423b2103a2c25a711b1a200000000825ac2e4458a097,
    0x16344468847174445c282342344654611ddd8818ca06c0ec444688360ac446328191d70850a60c22b85085a06116308c6883aab18463441d288a3b5005c751b1a200000020065ac2e44608097,
    0x2c6888d108e563444443456b1a2222c20b58d11110d04654c18d1089d2a60c65043e95a22344205d8d11110cf22b8428530617620cc6813a816348405c68db1a200000000825ac2e44788037,
    0x58d111a211ce54c18c848bd6344445841795a22321208ca98319410fe54c18c848792b4446423f5b13063211e8570850a60c36c4c18c847855c2842d030ab18463441d30aa501426c6d1b1a200000020065ac2e44788097,
    0x163444458459b1a22221a2c58d11132106654c18c148932b40c6424009532234421c4ad111940fdec68888b0797634444433cab1a063211dcd50b11320b7ac6888ca0767610d46883ae0456c5a8c4e1b1a200000000825ac2e4c6060b7,
    0x2c68888b08b52a60c64245495a223212094a9831a2112a56888ca07f1634444583ccb13063211e358d111940ed2c4198d0274d620cc6813a50f087509c54bb1a200000000825ac2e4c608037,
    0x16344445845b9530632122acad11190904e54c18d108972a60c64243a95a223281fccad111908fdac68888b079b6260c6423c7ae10a34098858d111940ed6a85889905bb620cc6883adb10663441d60a6a8a80cc6d1b1a200000020065ac2e4c6080b7
  ]

private def certLLRRRL : BTree := .node 18 certLLRRRLL certLLRRRLR

set_option maxRecDepth 4096 in
private def certLLRRRRL : BTree :=
  .leaf [
    0xb1a2222c22e4a991182917ec68889908352b444642414953063282294a9911a2110256888ca07f5634444583ceb13223051e8d50b11320b6ec6888ca076d610d46423a60c5905a9950bb1a200000000825ac2e4c60a037,
    0xb1a2222c22eca991182918a56818d108352b44464241595306328227cad03194100654c88d10889634444583cfb13223051ea58d031940eeaa85889825c1610d46423a910642c6d226bb1a200000000825ac2e4c787037,
    0x95306328230ca983190918256888ca082f2b444642416953063442284a983190910656888c847f76260c6503d3b13063211e9570851a04c3ea85889905bf620cc6883aab10663441d48ae602ca5c48bb1a200000020065ac2e4c788057,
    0x95322308a3858d03116118ac68888868bf6340c4c141c95a063212024a9911a210e656888ca07fb6340c4583d4b1a222219e8d8d031908ef2c4c88d10781634446503b71426c52544e1b1a200000000825ac2e50606097,
    0x4a9831a211cac68888b08c16344444345eb1a22221a0c4a9831a2113656888d108192b4446503feb1a2222c1e958d11110cf42a85881a25c3620cc6813a71626c40544cdb1a200000000825ac2e50608037,
    0x95306344239d8d11116118654c18c848ad2b4446424189530632121dcad111940ffe56888c847f9634444583d3b13063211e4589831908f06c6888ca07715c2844c1311b18463409d608a3b5005c751b1a200000020065ac2e50608097,
    0x58d111a211d1d10a71108d8e885388146c7282a26417e394151304bf1d8818d106d0ec40c681368762223441b2bb1111a04d96b10a8d1064d58854681326ae10a26418dd70851304c6eb85089906275c2844c1313b18463441d6d8c231a04eb44aab10225d6a1b1a200000802065ac2e50788097,
    0x2c6888d108eb63444458464b1a22221a31d8d111321076c68888868372a60c65045195306344222cad111a2103656888ca080b634444583d6b1a222219ead70851304c52a85881a25d5610d460a3ab04540d6d290bb1a200000000825ac324860a037,
    0x58d111a211dac68888b08cb2a60c60a463b1a2226420f4ad11190906e54c18d1088d2a60c60a44295a223282034ad11190900ec68888b07af6260c60a3d5ae10a26418ad89831828f12c6888ca077b5c2844c1319b18463409d70b4166849b90ab1a200000020065ac324860a097,
    0x12a60c68845c9532232822eca991190915e56888c848392a60c65044c95a063282014ad111a21022c4c18d1079d626446503cfb13223211e4d8d031940eeec6888d1077d610d46423ac15c4c5052263b1a200000000825ac324c687037,
    0xb1a222642334a983194119654c18c848c92b44465041e95a2232120eca9831a2114e54c18c8488f2b44468840995a22321203d8d111320f62c4c18ca07af6260c6423d6ae10a30518b58d111a20efea8588d105d7610d46503adb10663281d70b6166809b48cb1a200000020065ac324c68a057,
    0x2c6508d108d7634444c846bb1a22221a33b34285a80edd9a8429c076f2b44468143462234270a1a52e21110caf2c611899076f6340c6883b71428a905c751b1a200000000825ac4c44588097,
    0x58ca11a211b2c68889908d96344444346866850b501dc334285a80ec59a8429c0770cd4214e03b1762223441d040d1a5380e7eb88888b06056308c4c83b2b1a063441d90a256c146c8d1b1a200000020065ac4c44788097,
    0x16328468846db1a22264236d8d1111611aac68888868d2cd0a46813bc66a122609de4ad111a210d5d8888d02742c446c4c843581a362609d0d2e211160af6b8888d026076308c4c13bcb1a063409de0b82881a6c6d1b1a200000020065ac4c50608097,
    0x2c688899092481ae050b48db1a22344218b9414a1610a51b030d4266d2b44468149f8a90d3301b740ab28b10caec6508d107a96340c6883c30c2b590548d1b1a200000000825b14c44588097,
    0x58d11132124d035c4216920ec08b8884c6b1a2222c21239502a160fc11ac42d407d6ec4438884b095a22340a50550871160b9697108506569620cc4c13d50c8b5848c8d1b1a200000000825b14c445880b7,
    0xb1a22264248d8d11110d1e2c688899085d634444584258ea0542c19f39502a160fbdd888711094b2b4446814a1aa02e22c17452a31110cb0ac6508d107ab620cc4c13d40c8b5848c8d1b1a200000000825b14c445890b7,
    0x222c6232924d11631194922e5052858424b1a22221a10a35881a84fb256888d1096f1521a66036a6223417121a58c231a20f46c6508d0278d5181c4c82db02142bacc88bb1a200000000825b14c44708037
  ]

set_option maxRecDepth 4096 in
private def certLLRRRRR : BTree :=
  .leaf [
    0x1634444c849440d7138424558d11116109e56508d02986e540a8583ed72a0542c1f5cad111a212e1d88871109475421c4582e6ae02a328190d2e211a20ae6c6508d107af6308c6883c9a8c0e26416f0c0d82c48c6d1b1a200000020065b14c447080b7,
    0x58d1113212591163819492aec08b8884c5b1a2222c214d8d11110d0891b032d406648d8196a033376221c4425ad50871160b8a068d21c473f620cc4c13d00e04e825488bb1a200000000825b14c44788037,
    0xb1a2226424ba06b8d42122ec6888d108656344445842a95942340a62236065a80ce11b032d4066f2b4446814a38a90d3301b7d70151940c82b8888ca063b632846813c9b1a063441e00a2574145c8d1b1a200000020065b14c44788097,
    0xb1a2226424ad8d11110d1eac688899085ee5052858426b1a22221a11c7484a160dd1ca4250b0840ec4438884ad8a82d3109b6570851844c82c41989827a3632846813c80e04e825488bb1a200000000825b14c44789037,
    0x222c619891fec68888868f91d2128c13898e9094609c0956061c44e5656888d109511505a70136e81d45330178588b11320f26c419898278d6260c6883ba058b60a9950bb1a200000000825b14c48609037,
    0x163444458480b1a22221a3ec7484a320e2e3a4251827071d40a8c83418ea0546099dcad111a212a656888d029495405c4c12e9aa32234416a551911a20b4ec41989907af622c44c83d1b13063441dc868d02d6ca911b1a200000020065b14c486090b7,
    0x1634444584854458e32824247484a320e2a3a4251907051d2128c13808e9094641bb47484a304dce56888d0295f1505a70836f8a82d3841b6d51911a04b6ac41989907a7622c44c83d4b13063409dd891d02d25c48bb1a200000020065b14c48789057,
    0x58d11132126ac68888b091d6344444348995942344263d8d11110d0ad1b038d1066b2b4446884c095a2234425940d1b0b08e869710853056f620cc4c13c8110b6025a50bb1a200000000825b14c50608037,
    0xb1a2226424dd8d11116123ec68888869116344468843395942340a62a36071a20cee56888d109672b4446814b0ae02a340994d2e210a60ae2b8888d0263d632846813d1b1a063409e28b82941a546d1b1a200000020065b14c50608097,
    0xb1a2226424cd8d111161242c6888886915634444c8430b1a22221a16156071844e59d88871109772b4446884b4ae10a321194d2a311160b02c4198982793632846813d0110b6025a50bb1a200000000825b14c50609037,
    0x1634444c849cb1a2222c246206b85c41226c68888b085b2b2846814c646b123441f7cad111a2130a56888d0296ac446c2d0435ae02a340993d2e211a20aeac6508d107a76308c6813d4a8c0e264170091d02d25c48bb1a200000020065b14c50708057,
    0xb1a2226425b58d11110d285ca4265405cf4a8c388133ba5461c4099bd50b0e140d4ea85870a06a11d40b4602c166c0885196958ca11a21016c6508d108032a60c4c13df10e2c0a9c6a9b1a200000000825bb42446860b7,
    0xb1a2226425bd8d11110d27d4a4345c064363444443434a5461c4099f529c0e204fc2a85870a06975330388140e66c08b50169d8ca11a21012c6508d027e52b40c4c83e51624c025c68db1a200000000825bb4244689037,
    0x1634444c84b8b1a22221a5039414ca80b99d80a85a06d45ca817102eea5461c441a0d2a30e204d02a85870a06a3542c385034e66c08b5016a551911940bc2c6508d1080d632846813f4b1a223409ef0b4823449c751b1a200000020065bb42446890b7,
    0x1634444c84b9b1a22221a5139414ca80b91d84281a26d54a7038813efb1a223211f5d50b0e140d36a85870a06956328464240e66c0995016bd8ca11a21002c6508d027e72a60c4c83e611e21d08c68db1a200000000825bb424468a037,
    0x1634444c84bab1a2222c25658d11110d291ca0a71025d2a56438882a8a5461c0899d58ca1190907ea85870a06bb1560b80a2bbb1942344203d88b11a21102c4c88d107bd634446813df13562909c519b1a200000000825bb424c6060b7,
    0x2c6888990977634444584adb1a22221a52b9414e204ba1ca4271025ca558c28192adb1a223281f758d111908fb2a85870226b35c284642356b116234421c58ca11a04fdac6888d107cd626446883e513522b08c50bb1a200000000825bb424c60a037,
    0x1634444c84bcb1a2222c25458d11110d2994a0b51826434a8c3888333a5381c409f5d50b0e204d6aa660710281ecd8118982d5b1942340a0458ca11a04fe254c189907c7634446883e10c5b1a05225cb1a200000000825bb424c687037
  ]

private def certLLRRRR : BTree := .node 18 certLLRRRRL certLLRRRRR

private def certLLRRR : BTree := .node 36 certLLRRRL certLLRRRR

private def certLLRR : BTree := .node 72 certLLRRL certLLRRR

private def certLLR : BTree := .node 143 certLLRL certLLRR

private def certLL : BTree := .node 287 certLLL certLLR

set_option maxRecDepth 4096 in
private def certLRLLLLL : BTree :=
  .leaf [
    0x2c688899097b634444584a9b1a22221a53b9484e204b91ca88710255b4a8c3888338a5461c4419b550b0e220d7aa85871026b8cd8118982d68ea05c4096258ca11a21026c6508d027f5634446883e2b1a223409f00b6062989c499b1a200000020065bb424c6870b7,
    0x58d1113212fac68888b0957634444434aa72909c4417339414e204b9dca88710255d634446503eda5381c441f6550b0e220d6ea6607110821542c388835866c09c4416c58ca11a20fe6c6508d027ef634446883e7b1a223409f18b6022b88c48bb1a200000020065bb424c68a057,
    0x2c688899097f634444584afb1a22221a5729416a304c89ca4271025c763284650420b1a223211f7d50b0e108d7eb8508c846ae8d81a85831cb1162340a2258ca11a04fee54c189907cb634446883e402c8326d225db1a200000000825bb424c787037,
    0x1634444c84c1b1a2222c25a58d11110d2c54a0b819464f4a8c3888335a5461c4419958d111908fc2a85871026af6328464240f66c0a14c16cd8ca11a0500ac6508d027fd2a60c4c83e402c8326d225db1a200000000825bb4250687037,
    0x2c6888990985634444584b3b1a22221a5958d1111610d54a43899064e5d8844c82aaa5461c4419fd8d111940fc69518711067963284650410aa161c441ab336051a20b6ac6508d107ff632846813fdb1a223409f287a863425c48db1a200000020065bb4250689057,
    0x2565089908632b2842c24212ea10a701d9aacc0cc0903ac6888d108636344464242166850b501d9d4e10e10903a561189907fb6340c6883fd15442905c751b1a200000000825c04c44588097,
    0x4aca113210ca565085848445d4214e03b52ea10a701da3b0a10b40d36c6888d108656344464242266850b501dab34285a80ed2b8888ca069b2b08c4c83f4b1a063441fa0910429a6c6d1b1a200000020065c04c44788097,
    0x12b2844c843395942168216caca10b090acba84899077d2b2844c8410761422609ac58d111a210cec6888ca085b6344464242b668523441df58d111a21042b8888d026b12b08c4c1404b1a06340a020930c2945c751b1a200000020065c04c50608097,
    0xae141c44252d8ca11941292b8887110949634446504a52d581a221edb22c4d111066b85070a0885542c38113fdaa321c089fbd88b11a04fdec6888d10885626446813fd1051518546d1b1a200000000825c5424458a097,
    0x58ca119412a2c6888ca094d6344464249f644a8b8120ad4cc0e220d92a85870a07fd546438503f3a9c21c409b0d8ca11a21112c6888d108876344468143611a42906c6a9b1a200000000825c54244686097,
    0x58ca119412aac6888ca094f634446424a060ca998120a550b0e140feea85870a07f1546438503f5aa321c281f954e10e204d82c6508d1088b634446814370c6a5888c6a9b1a200000000825c542446860b7,
    0x1632846504a9b1942321250d8d1119412aec6888c84944539427083dc60ca938420d54cc0e220d96a85870a07ff542c38503fcaa321c281fcd5190e140fdac6508d0287163444688446b1a22340a1c8b18ad0854751b1a200000020065c5424468a097,
    0x15c2838884adb1942328257d7110e2212b2c6888ca095d634446424a3644aa32120e570a0e14111ea85870a080554643811400ae221c08a1d588b11a21022c4c88d028096344468143b01d729052899b1a200000000825c54244786097,
    0x570a0e2212eeb8887110975634446424b02d4a0b111ecb2254588904d912a2c448255c283888451ae221c21224588b11a20feac4c88d107e96344468143c015a9905c519b1a200000000825c54250606097,
    0x2c6508c84965634446504b26458888d208b2254444d046a858710281753303881362aa321c44205d4e10e220d8ac6508d0287d6344468843e02cb038d226bb1a200000000825c54250687037,
    0xb194232125a58d1119412cec6888c849625a9417103da644a8b8820bb22545c4105aa66071106cd542c388140ca9c21c441b1d5190e22102ac6508d028816344468843fb1a22340a1e8b28a1985c499b1a200000020065c54250687097,
    0xae141c40a5fd8ca119092d6b888711097f634446504b564588c0d20c32254604d062b850708489b5c44385044db1162340a00d8ca11a05106c4c88d108036344468844102c8856d525ab1a200000000825c54250707037
  ]

set_option maxRecDepth 4096 in
private def certLRLLLLR : BTree :=
  .leaf [
    0x2c6508d02979632846424b7b1a2234425e58d1119412dd83623034836c195181341baa161c40a02d4cc0e108d9ea8c8711080b53843850367b1942340a2958ca1190912ac6888d108a56344465044a014ae205a26bb1a200000000825c54448707037,
    0xb194234425f58ca119092e6c6888d1097b634446504b8b1a2232125b14e50e140f75832a70a083cc195385041daa161c44204d50b0e20501ea8c8711080d53843850368aa321c44201d8ca11a2114ec6508c848996344465044bb1a2232122486608a82d1ae2b1a200000020065c544487070b7,
    0x2c6508c84981634446504c035462344163d46311a20bc6c6508ca08ef63444642477ae141c2122757110e14113ac6508c8489d6344465044e0150ea91a263b1a200000000825c54450687037,
    0x58ca1194130ac6508c14983634446884c2b1a22321260a3630e220bbe951871105f94a7038502fca5461c4417dd4cc0e140da6a858702281b53843888369aa321c40a06d8ca11941142c6508c1489f63444688450b1a223212278b480e99194a3b1a200000020065c54450708057,
    0xe505285838146c0c3509b89a9c0cc08fc1116309989236328468846b8a90d42c23054e10e108d86c6508d108c56340c68843d105159a548d1b1a200000000825c54c44588097,
    0xe505285837e72a0542c19b9aa30cc08d01035c42169155c0538504608a90d42c22d57110e1410f2a70870846c12a0cc4c1463105a5848c8d1b1a200000000825c54c445880b7,
    0x4aca113210b9ca0a50b0706e540a8583397622226419b4ad111304faeb88170148f15c213850464ae029c2822ed5190e044fda545889828b36260c681403105a218526d1b1a200000000825c54c4458a097,
    0x760462641bba22c643892622a4350b08acc54606a1468ae221c2821f4a8b11321159d0a162228d16340c68843e1036a82548cab1a200000000825c54c44608037,
    0x1d81189906f0e540a85833254c619881baa06b88c61266b80a70a08c35c053850454ae221c2821fd7110e1410d9d0a166208d92a2c44c845eb1a0634421b8b28a5848c8d1b1a200000020065c54c446080b7,
    0x1ca0a50b06f72b2844c142146b10350a0fa06b81c292362a4350b08ab63444642467a9c21c441b3d8c231a2117ec6508d028a96340c6884401024e825c88bb1a200000000825c54c44708037,
    0x7282942c1bfbb0231320de5ca8150b0670e540a8583337622226419a206b89c212422a4350b08b75c053850455a9c21c441b457110e1410eec6508d108cb6308c688457b1a0634421c0a2ca4448c6d1b1a200000020065c54c447080b7,
    0x760462641be39414a160df2c6888c84986e540a85833a7622226419d58d1119091e6b80a70a08b15c213811455aa321c28203d8c231a21162c6508d028ab6260c688407105950ac968cb1a200000000825c54c4470a037,
    0x25650899085ee50528583807290942c1b8956065888cddd88889906776344464247aae109c28231c5416a06518ac6118d108b96260c6813fc01dad10546a1b1a200000000825c54c44786097,
    0xe505285837a95942260a11236065a80dc1035c62149175c05385045e8a90d42c22a58d1119091a2b88870a08832a0cc4c145e1024e825c88bb1a200000000825c54c44788037,
    0x39414a160e0a56508982846e52128583727290942c1b83b1111320cd51163899092b6328468846c8a90d42c230d7014e14115ab88870a087563284681457b1a0634421c8b28a1945c8d1b1a200000020065c54c44788097,
    0x1d81189906fae505285837db1a2232126239484a160dcdd85089906e76344464247b8a82d40ca2fd7084e04515a541989828bf63284681456144b108d168db1a200000000825c54c44789037,
    0x1d8118990712556217023eb3546188899b57102e1411f2c6888c848fb1521a8c145daa321c441fa55190e220fca541989908c96260c6813f302b66d08c4e1b1a200000000825c54c486060b7,
    0x3b0231304e16565089828486a7031113ec40d7202d23fd8d1119091fa2a0b51828b95c21388145aaa321c441fd55190e220fe2541989828ab6260c688405105958a894ccb1a200000000825c54c4860a037
  ]

private def certLRLLLL : BTree := .node 17 certLRLLLLL certLRLLLLR

set_option maxRecDepth 4096 in
private def certLRLLLRL : BTree :=
  .leaf [
    0xe50528c838b95942260a12956069c20cea568889907db2b4444c13ecae205c2824058d1119091feb84271108cd5c21388145caa321c441fcd5190e220fdec6508d028b16260c688406b13063442020ae8a19652911b1a200000020065c54c4860a097,
    0x1d811899070d2b2844c8427760462609c247502a304fba568889827dd63444650482b1a22321240d7084e22116eb84271028b354643888409aa321c40a0458ca11a2116ec6508d028b36260c688409b1306340a0408e5700a8948bb1a200000020065c54c4870a057,
    0x1d811898270f2b2844c14292ac0cb88199a22c70169212c6888c849071521a8c84578a82d460a2a55190e221006541989828c16260c6883fe105ba06d225eb1a200000000825c54c48787037,
    0x728294641c547484a305098ab032e206711d2128c141f95a222609f7d8d111941216c6888c849091505a8c84658a90d46422fd5190e221002c6508d028bb6260c6883ffb13063441fe8c35159a5c4a1b1a200000020065c54c48787097,
    0x760462641c44aca113210aa565089828511d2128c142095942260a1058d11194121ec6888c8490d1505a8c84618a90d46423155190e20500a541989908c32a2c44c8462b1306340a010a2cac425c48bb1a200000020065c54c48789057,
    0x2565089908605581c60a33b762222641a04ad111320fc2b88170a09236344464248aae109c40a3ad5190e04502a545889908b96260c6813f50ac82905a519b1a200000000825c54c50606097,
    0x12b2844c142b3546188899e206b84469226c6888c849111521b881472b1a22321234d7110e22113aa70870a06c52a0cc4c1456085163aca50bb1a200000000825c54c50608037,
    0x4aca113050b11b038d106e72b4444c83f17622226099e58d111941232c6888c849136328468846dae029c40a3954e10e140d8eb88871028916328468145fb1a06340a2189301a9a546d1b1a200000020065c54c50608097,
    0x1d811898271f634446424c5761422641ba9aa30cc40ccab88170a092b6344464248bae109c2123955190e141032541989828af6328468145e0848e825a50bb1a200000000825c54c50609037,
    0x3b0231304e42c6888c8498c556246113ef35461a8419a58d111941242c6888c8491b5c21384246faa321c28206ca8331305176c6508d028c16260c6883fb02c0ac6d425ab1a200000000825c54c50707037,
    0x95942264216bb0231304e311ac48d10840ec4444c133db1a22328247d8d11190923ac6888ca08d51521b88846fa9c21c441b4d7110e205136c6508d108c36308c681462b1a06340a220a2cac425c48bb1a200000020065c54c50708057,
    0xec08c4c838e760462609c6a36071a20dd15318662072e81ae331049b40d7198824d45486e2211ceb84270a08e31521b88846eae221c4422857110e205129d06266208d92a2c44c8463b1a06340a228a68b184992d4b1a200000020065c54c50788057,
    0x39414e220e6dca0a71027368d81c68837646c0e3409bb3b1111320cfdd888898267e81ae350849c40d71a80a4e45486e2211d2b80a71108e75c053881473ae221c44225d7110e20512ec6118d108cb6308c681465b1a0634422358d031a051185918ad10546a9b1a200000802065c54c50788097,
    0x728294609c8caca119090c51b030e2272a6a8c381133e4458c331249d8d11190924a2a4351828c96344464246ba9c21c281b24a83318291c2c6508c848dd6340c68844f085ae025a50bb1a200000000825c54e48609037,
    0x1ca0a5190726ec08c68139a72a054641a0b9502a304cf8d51870a0682ec284681395b1a2232824a58d11190924e2a4351908cd5c053881464a9c21c281b2d7110e20510ac6508d108ed63284642470b1a06340a248a2ba8325390ab1a200000020065c54e486090b7,
    0x1ca0a51907252b284650432760463409ccb9484a320dd9ca4251826e8ec284681396b1a2232824bd8d11190925a2a4351908cb6344465046cae029c40a31d7110e20511ec6508ca08e76308c681470b1a06340a260aa8b1825a4ccb1a200000020065c54e48789057,
    0x2c6888c8498e5581c65033535461c4419ad7102e221266c6888ca0933634446424988a82dc0523955190e22102e54198c848e56260c65040b0448a86d131ab1a200000000825c54e50687037,
    0x256508ca0866ec08c60a39c46c0e3441cb1aa30e220cfdd8508c8472f6344468849cb1a2232824dd8d11190926ac6888ca08db1521b811475a9c21c441b357110e10914654198ca08e72a2c4688470b1a063212290aa8ae025a50bb1a200000020065c54e50689057
  ]

set_option maxRecDepth 4096 in
private def certLRLLLRR : BTree :=
  .leaf [
    0x1d8118d1073cec08c65039d760463211ceb9484e140e61ca427084730ec284650398761423211cc58d111a2127ac6888ca093b6344464249dae109c4423a45486e2211da2a4371028ed5c443850453ae221c21229d8ca11a211d254588d108ed2a2c4681476b1a06328229d8d03190914c6ae815425368cb1a200000802065c54e50789077,
    0x8d11868c37a4688c3461be952866308e3cd5184630963191522e037a8c8a91701bdd89911a210a2b84270848ad1505a84345e0ec16a08c6d1b1a200000000825c55694809077,
    0x1336111a42222275162262152870b08e00d4e045c09754c6838423df8c8a91701be46684d420e66b84270848ab5c2138424540ec14c0546d1b1a200000000825c5569480a077,
    0x266c30348560b52a80b4c546c0d3221bf2159899110bcd4e045c094c6a7022e04a7ad0863281c256a031a20e36b5018d107195c05380a4570ec14c0546d1b1a200000000825c5569480a097,
    0xa82b85306f213a622c443122355181a631aa30846529502e5811694b4c4c38883e0701a9950218ca5310a6131a334246066f31521a8c1459105b04489699b1a200000000825c556949060b7,
    0x4688d3841bfa14b89c210b8274c5190866446aa7014c73546118c2559aa308c612a902e58d1095b4c4c38883e3ad0863281c7588b119410b6c4588ca085762644688425ae029c4422e07a015aa89711b1a200000020065c556949090b7,
    0x266c2138842444ea3034c32a50e2609cd1a9c0838529102e561189494c4c38883de94a6214c261b80d4818d08633426a107355c0538884580c5ac348c28cb1a200000000825c5569490a037,
    0x99b0c4c21682d4aa3213191b034e1072685662701430353811702549a9c08b812a102e5711095f4c4c38883e5b1162328213d88b1194109233426a107376264468842cae029c4422e8728b866d1911b1a200000020065c5569490a097,
    0x1336211942309d311622171aa3084652c102e542169614c6838813e8701a917021738294842d08eb84271108dd5c21388846f1541630ca899b1a200000000825c55694a06077,
    0x266c50328588d81c64238146c0e3211c19a9c08b8127cd4e045c09408172a80b4a3701a9330212d6a031a04de6b5018d026f15c21388847001494885a699b1a200000000825c55694a06097,
    0x234471a20e091a238d1070013a628c84303546118c2599aa308c612c902e54e1096b054cb8883e98c8a91701bfc64548b80dfac4c88d1084d5c213888473ae109c4423908e5a02a8c6d1b1a200000020065c55694a09077,
    0x266c8c2284c8d81866237742b30b11211215985889084d5184e029588172c2134a28c8a9c441ce56a031a04df2b5018d026f75c21385045f105b046c94d1b1a200000000825c5569c8860b7,
    0x8d1196a03882a0acb881c3952866340e48a94331a07226a8c27084c140b94b88260d2e20e220cc2322a5190725191528c8391ad4063441c4466849c20e1ec6888d108d8c52a16a046cb1a2234423588e5a01a546cab1a200000020065c5569c889077,
    0x10a5c2c44852133616144242a50e1681bc21598988508cd4e0518295c8172b2144a18c8a94219c656a031a20e46b5018d107215c0538504620e50d308cb0ab1a200000000825c5569c88a037,
    0x214b85a810a8266c2e2085254a1c2d03822a50e1681c09a9c0a3212fd02e566209694c6838503e48c8a94641c856a031a20e4ab5018d1071f5c213850461ae109c282300b600cd65c511b1a200000020065c5569c88a077,
    0x2a0ae3441c5950571a04e2d1b034e1073c8566270843342b31380a199aa309c212f8d5184e0297c8172c6884be40b96340a5f53130e220f9e989871027cf5a10c68839eb1162344219d88b11a050ce33424e1071719a1270138b8a90d46423345486a3051985b43a1a889711b1a200000802065c5569c9090b7,
    0x234471a20e291a238d0271454a1a8c83932a50d4609c99aa309c21308d5184e029848172a7084c240b95380a6152e20e220cc697107102663191528c83938c8a94609c9d6a031a20e2ab5018d027155c213888474b1a22344236d8d111a051b468e0172a8c6d1b1a200000802065c5569ca09077,
    0x2a0ac4689c6a34461a84e651b032c4470e54a1961438535381380a5b2063a19512dab4218d1070f19152708385ad4063211ccc6684a10ce36b84270a08c71505a81946312a14a05a919b1a200000000825c55898886097
  ]

private def certLRLLLR : BTree := .node 18 certLRLLLRL certLRLLLRR

private def certLRLLL : BTree := .node 35 certLRLLLL certLRLLLR

set_option maxRecDepth 4096 in
private def certLRLLRLL : BTree :=
  .leaf [
    0xa82b31a071c852e266043242971330218952871940e28a9438ca07126a7027084bd3538138425e2063b19412e698d070a07cd5a10c688386ad0863441c2d6a031a20e76b5018d107395c213850465ae109c282320a2ba0b853511b1a200000020065c5589888a097,
    0x11a238d107368d11c68839a46c0e3281c5a36071844e24d4e04e109706a7027084b740c7533025c2063a99812de98d070a07d55a10c68838bad0863409c4d6a031940e6eb5018ca07355c213888476ae109c4423a8b500cd65a8a1b1a200000020065c55898a07097,
    0x256508990924ec08b50848395a2226423e162545311056c6508d108f963444688492ae205c44241b22c45a110565458898282b626446814150152258ca6d1b1a200000000825c56044589077,
    0x4aca11321246565089908faec40b50848d95a2226423f066c4d1110483362688882963284688493ae045c4424258d111a211fd832a4c188356260c68141b0450a58d16d1b1a200000000825c5604458a097,
    0x76045a84248045d918291fdd8816a10914ec40b50847c08d7130624506654e10904ec6508d109035c40b88847f40d7130624830654e029076c4198d1083b6260c6814131622206caa99b1a200000000825c560447060b7,
    0x256508990928ec08b50848576045a8423d3b102d421201d8816a108f058b13881419b194234424058ca11a051e2c6888d109056344468147960d89c4420f306c4e221072c4588d028336260c68841eb130634420e0b543408ca6d1b1a200000020065c5604470a077,
    0x4aca11321254a12b8c14908ec40b50848b95a22264241846b8d03122c332a8c8483163284688496b194234424358d111a212111163881692b6260c681418044b106d1a99b1a200000000825c56044786097,
    0x12b2844c849795942264243caca113051ee5688899090b2b4444c147a2c4aa260a0e58ca11a21216c6508d028f563444688497b1a22344243d8d111a051ed91628d028392a2c44c141cb1322340a0e0b10119a5a8d1b1a200000020065c56044789077,
    0x12b2844c849995a2226424c4ad111305222568889908ee58951622411b194234424d58d111a05225912a2c4482d6260c6814110a509905c4e1b1a200000000825c56050606097,
    0x4aca1132126e565089829172b4444c148a2c4a8a7020b96254538104ac6508d029156344468849bb1a22340a45b22c45a8105d91622d408252a2c44c8414b132234420a0aec2c048c711b1a200000020065c56050609077,
    0x1d8116a029321176161448976205a8424c846b85889225531889905e36328468148eb1a2234424752a30e044beec4198d0282d6260c68841612ea106d425cb1a200000000825c56050707037,
    0x9594226424e3b022d40525656888990918ec40b5014912c4a8c68209d8ca11a05242c6888d1091f6344468148da5381c4417e322546341062c4588d028356260c688417b130634420a8825ac1a5c499b1a200000020065c56050707077,
    0x76045a80a4d045d8c151269d8816a1093411ae306249a54c6206897dd7022e20526902ec64289355c40b88849a40d7191124d546311844bee30a988865f718a8c4582fb0ac08b0cc46bb1a200000000825c56050787037,
    0x1d8116a109381176381149376205a8424d846b8d18126dd8816a02924a97044c82fc2c4aa32820dd8ca11a21276b811710292c81ae346049cae205c40a49b22551845076c4588d0283b18a8c4582fcb132234420d8a6005aa9c2e2b1a200000020065c56050787097,
    0x9594226424f3b022d42125dd8116a0292eec40b50849476205a80a4a162551321078b12a898283d5c08b888494ae045c40a4a58d111a2127ab881711092f5c40b8814976458a34420f322c51a0507a5458899083d2a2c44c141eb132234420f589911a0507849187510546a9b1a200000802065c56050789077,
    0x36261a30196a22c62328df51a230e146fb2a2c44584689516222c233868d80a711a1c14a4e106fae50528c837d02d70449c28bb1a200000000825c57e94909037,
    0x28cd4e109806c4c346032f36261a30197206b8a3210bd0a5c4e1085f4c6828c84c074889a30238ca8b111611aa545888b08d319a1270842f8e9094642178b41ac2699911b1a200000020065c57e949090b7,
    0x519b1a212ecd6a065407c46b5032a03e140d71464219029ca9c213151a238d107074b8827084bb7488995022dba444ca81169c14a4e107071d213888432b1a223442628a8210c66cad1b1a200000020065c57e94a09077
  ]

set_option maxRecDepth 4096 in
private def certLRLLRLR : BTree :=
  .leaf [
    0xb1a21a842d0d8d02998167ec6886888b3f6340c681519b1a21c4428cd8d0299813b6c68868889db6340a6444cfb1a21a30267d8d029981336c688688899aa111c2c4070a068,
    0xb1a21a842d158982998167ac6886888b3d6260b8814efb130532227758d111a213bec68868c09dd6260a6444d0b1a21a3026858982991133ac68868c099ca111c2c50706068,
    0xb1a21a842d1d8d10d181682c6886888b3b6260b8884f09422dc05299d8d111a213c254198c14a672a60b8424e995a22321274d66206341336b84285a099aa111c2c50707068,
    0xb1a21a842d458d10d18169ec6886888b49610d38884deb086932226d584349981346c6888d109bd634434444dab1a21a30268d8434a10d336c688888699ab511c2c50706068,
    0x1634435085a9b1a21a302d358d10d111696c6887110a376344344451ab1a21a30278d8d10d181372c68868889b7634446884d5ad182340a6758d11116133ac6818c8499ab511c3244706068,
    0x2a70168c09e7538432844f3b1a22344290d4e10e22147ac6886a10a3d6340b2a04f3b1a21a22279d8d02ca1134ac68868c09a4b53a12c406890a8,
    0x58d10d1816aec6886888b5563444688522b1a21a8428fd8d10d111472c68871109ed634434604f4b1a21a2226ed8d10d18134e870a458899ab53a12c4c6860a8,
    0xa9c2195027ad4e10ca113caa7087110a4163443508520b1a21a2228ed8d10d1813d6c68868889e5634446884dfb1a21a3026a54e111305336c6888d0299ab53a12c50689028,
    0x58d10d1816bac6886888b5b63443888526b1a21a8429258d10d1813eec68868889ef634446884e7b1a21a22270d8d10d18135a870a898299ac96212c4068a088,
    0x58d10d1816bec6886888b5963443508525b1a21a22291d8d111a213f6c68868c09f9634438884e5b1a21a2227058d10d18135ea708318499ac96212c4c6860a8,
    0xa538117027340d52838562eb3102e209cd10ac871158baa16222c27347423106562ec68871109cd2a60b88158b95a22340ac554e02626133ac419899099cc96212c4c6870a8,
    0xa5380a70271529c0531138e94e04e029fd4a7014c44f9b1a2234427f58d10d1813e6c68868c09c7634434444e2b1a21c4426c511a2a161336a701310699ac962130446860a8,
    0xa8c60a7027c5463053113eaa3184e029d1518c14c44e4b1a21a3027d58d10d1113e2c6888d109d1634434604e4b1a21c4426cd31a0e14133ab460318499cc9621304468a028,
    0x2c6506a10b65634434605b2b1a21a222d83a620e221351d46050b09a76328340c4e975421464269d8d10d1113a6b11185309bf5c08c05a4ddae20606526e84c5304b624cd8d10000000040dd11c2c40787078,
    0xb1a21a842d9ca99099816c6c6886888b632a6438814d595321421a68ca434e1413c654c850b099f2a6428434d0b016a321278d8d111a21356c68888b09a3634444584d0b1a22221a67821d42271e54d8d10000000040dd11c3244706078,
    0xa9c21950280d4e10ca113fea7087110a556344350852ab1a21a22293d8d10d181406c68868889ff634434604eba9c22260a67d8d03132137ec68888b09a9634444434d2b1a22340a67821c42270b46d8d10000000040dd3a13244689038,
    0xb1a21a302dad8d10d1116d2c6886a10a5763443460529b1a21a2229458d10e22140ac6886888a01634434604eaa5c0a14c278d89830a0d37698d08d109ab634444434d3b1a22340a68021481b69132d8d10000000040dd3a1324c687038,
    0x2b8506444a62cd5022235b8b1a21c44298ba620a3216e2b85062229d8d53022235b4754214642da58d10d1113b2b3108ca09b35464421a4d0b1162344268028360caa54cd8d10000000040dd6212c40787098
  ]

private def certLRLLRL : BTree := .node 18 certLRLLRLL certLRLLRLR

set_option maxRecDepth 4096 in
private def certLRLLRRL : BTree :=
  .leaf [
    0x2c68868c0b73634434445b6b1a21c4429958d10d4214bac6886888a58e528445850195320c68293ca99063094a2c68888869ad634446504d3b1a22321269030540ab1d4cd8d10000000040dd6213244686098,
    0x58d10d1816e2c6886888b6f6344350852fb1a21a30296ca99063094b13a608d02b6aac6428c852a95320c68294d4631132135ac68888869af634446504d4b1a22340a688310b0369132d8d10000000040dd621324c687038,
    0x2c6886a10b79634434605bbb1a21a222dd58d10e2214c254c88ca0a5f2a64460a52e72942260a8158d10d11140e54c88d10a552a64465052bb1a2222c26cd8d11110d36298d089909ab6340c6504dfb1a2232126a810a70344a72d8d10000000040dd6a23248707038,
    0x195608832b7919a8421a50750d6222c294d8d10e221422c6886a10a0f634434445047542146428038a9111613b2a85888329af546446114d3b11623442688a8b8046a54cd8d10000000040dd8a12c40787098,
    0x58d10d1816f595604606b6f2a6428c150368d81181adad8d10e221426c68868c0a0b2a6418d04ff95320c6128058d111a21362c6888ca09af6260c6884dda9c22161267864422251d4cd8d10000000040dd8a13244686098,
    0x8cd40b88282c66a05c0941a33504e02a0519a81702501b1a21a302834a990630941654c85190a052a6418d0501b1a2234426cd46310b4135ac6888c849ad4b8146884f1b016a260a78836360250b46d8d10000000040dd8a13244689038,
    0x2c6886a10b892b40a6605c1b1a21a222e0ca0a6e20546e568150b09b52b40a8434db95321c28268580b51a2146ec68888b09b7634444434dab1306321268022b614b2e68d8d10000000040f111c2c4070a078,
    0xb1a21a842e2d8d10d18170ac6886888b80e94228585abb1a21a22299bb084e2213d6c68888869d35888c0534f2ae04614c27b022c623b2a4cd8d10000000040f111c2c50587078,
    0x2c6886a10b8d2a60a6605bfb1a21a222dfca982e20537a54c150869b92909b85051a95321c28267d80b5190946ac6888d109bd634444584dcb1a06321267840c22372a54d8d10000000040f111c2c50706078,
    0x1634435085c7b1a21a302e1d8d10d1116fa52c270a09e0e94228585aa76109c442793b102a321376b3108d109e5632846504f0ad18222c2d556a1113213744460073b624cd8d10000001002f111c2c50707078,
    0x1634438885cab1a21a842e4ca982d181722c6886888b90e88542c24f47602a14c27abaa11190934eb11185069eb5c08c2d04f4ae20632826982345026e5a8d8d10000000040f119d2e44588098,
    0xb1a21a302ea58d10d11173ec6887110a8b63443508539b1a21a30286d8d10d11142a54c85190a51634446884e7b1a2232126e846c80376b88d8d10000000040f16212c4068a098,
    0x1634434605d5b1a21a222e5d8d10d4214eac6886888a696344346050e95a04c61286ca990a3214a6a3188990a49634444434e0b1a22340a6d0362403b0b46d8d10000000040f16212c4c68a038,
    0xb1a21a302eb58d10d11173ac6887110a8d6344350853bb1a21a2229b3b0849c2143ac68888869d95988460a4f8b1846264277034460b562acd8d10000000040f16212c50587098,
    0xb1a21a302ebd8d10d111736c6887110a8f6344350853cb1a21a2229ad8d10d18143e54c85190a4f634444434e1b1a06340a690443a2471a54d8d10000000040f16212c50686098,
    0xb1a21a302ec58d10d111732c6887110a916344350853d54c0cc68338394150a6143558c831a0a514b5042985ada9c06328269d8ca11a213b454c82c4b2a4cd8d10000001002f16212c50687098,
    0x2c68868c0ba7634434445d0b1a21a8429f58d10d1114dec68868c0a192b4098c250a95321464295d8d111a213a2c68888869c54c6846504f1b1a22340a6d836240370b46d8d10000000040f1621304468a038,
    0x2c68868c0ba5634434445d1953054642a158d10d1814e254c13184a6b6344344450b9532146429558d111161392c68888869c76340c6884d4b1a22340a6e021682b69132d8d10000000040f16213050687038
  ]

set_option maxRecDepth 4096 in
private def certLRLLRRR : BTree :=
  .leaf [
    0x1634435085dbb1a21a302ed58d10d111766c6887110a92a981b88166c7610a3282863aa10e1096d2b3108c849f55c40c2984d0b184634427782c440aae568d8d10000000040f16232e44588098,
    0x18b0a05a89e76344388854aa9c21a842a058d10d181501ca0a05389e74388c2984f3b1846168279864412ad2b68d8d10000000040f16264040608098,
    0x66c0a264279d8d10e22152ea7086a10a8363443460541b1a21a2229fb948511613cdca888d109a54b8844584f3b1942264279d8d0319413485360422d6368d8d10000001002f16264050608098,
    0xb1a21a842f058d10d18177ec6886888bb963443888543b1a21a302a14a98318294f2c6886a10a25634434445105632234429554631194149ac68888869cb634444584dfb1a2232126f030211b4d132d8d10000000040f16a22e50707038,
    0xb1a21a842f0d8d10d18177ac6886888bbb634438885449530632829eaa6071a219cac68868c0a22ec21388151056322340a95d8d11116139ab3108d029fb5c2144c14d5b194234427858ca11a053bc42e85828e12ad8d10000001002f16a22e50708058,
    0x1634434605e6b1a21a222f2b8295130544a56815182a8b2b4098d053495a04c6129bca990a321402c6888ca09c5634446424e0b1306340a69822c60b56b88d8d10000000040f18a12c4068a098,
    0xb1a21a302f3d8d10d11179153030e22a996344344454cb1a21c4428abb084a321819c54808b89d9542c4419525b032a26426d040d16b7224cd8d10000000040f18a12c50587098,
    0x1634434605e8b1a21a222f1ca982a30544254c13184a1763443888516b1a21a30289ca990a3213fec6888d109cb634446504e3a9c06141a67840d16b7224cd8d10000000040f18a12c50686098,
    0x2c68868c0bd3634434445e2953054642894a982630943ec68868c0a292a6098c251395321464280d4631132149ac6888ca09c9634446424e1b016a260a8d0563a0172246d8d10000000040f18a12c50689038,
    0x1634435085ecb1a21a302f5d8d10d1117a9c14a4606a176344388851776109c28301baa10e109402a8588990a47546446884ddb032a340a6f0acc8024e568d8d10000000040f18a32e44588098,
    0x1634435085efb1a21a302f758d10d1117b6c6887110a9b18a8b84251295a0634429d4ad0319414fa56818c14a732a644688502b1a22264274546311941492c68888869cf4b8146504d5b016a32128d822211b4cc46d8d10000000040f19222e4470a038,
    0x172a0a16140d4ac860c49d8e98817104d17152044ca749b1a08c613454ac861429d3598846505037152042d276474a0d18140ec6888c849d92b2835084d1b1a22340a74856160171a46d8d10000000040f1b212c50707038,
    0x2ec40a81a961ae2054614b2c6886a10a30ac2c111a5b052960889ad8474a08c0d4b23a884606a4f2b28231852c95a2118c2938641b04aa368d8d10000000040f1b30404070a078,
    0x2c6886a10be9634434605f3b1a21a222f84a434e2213be521a50869db2b40b8424db9486942c278d80b5190936ec68888b09e3634446884efb1a22221a76842c22171a54d8d100000000410511c2c50706078,
    0x2c6886a10beb634434605f2b1a21a222f8ca0a6e205466505a70849dd2909a85851a95a05c2126d580b51909372c21a8ca09a3634444584eeb1a063212768a3222175c58d8d100000000410511c3244706078,
    0xb1a059502fbd8d10d1117dec6817102aa563443508552b1a06141a7fd8d1111613fea7088990b436340c2984f2b1a22221a79005444376b88d8d10000000041053a12c406890b8,
    0xb1a21a302fd58d10d1117dac6886a10aa76344344454fb1306141a9458d111161402c4c18982a454b8142835a5a634222c28d034240bb2354d8d10000000041053a12c4c6860b8,
    0x57102d181552b8816818a9d63443508554b1a21a222a7566210b4169eb50881a2b3b1505a85853395065464299844574332245d8d10000000041053a12c4c687038
  ]

private def certLRLLRR : BTree := .node 18 certLRLLRRL certLRLLRRR

private def certLRLLR : BTree := .node 36 certLRLLRL certLRLLRR

private def certLRLL : BTree := .node 71 certLRLLL certLRLLR

set_option maxRecDepth 4096 in
private def certLRLRLLL : BTree :=
  .leaf [
    0xae205a302aad5191084d53ac6886a10aab6260c28354e8ea0540ca764ad10a3053b2b50885a0b47598842d05a4ae10a32826d58ca11a213685468a447224cd8d10000001003053a12c4c6870b8,
    0x1634434605fba9c22141afbd8d10e22156ac6886a10aad63443444550b1a2222c280d4e11130567ec68185309eb634444434f3b1a22340a76834315c70a46d8d10000000041053a12c50689038,
    0x1634434605f9b1a21a222fc58d10d42155ec68868c0aa36260c28354fb130614c294d2e050a6169ac4c18506a39634444434f4b1a22340a770306d4369132d8d10000000041053a1324c687038,
    0xb1a21a842ff58d10d1817f6c6886888bf963443888558b130622c2abd8983102d54ec4c188b0a57634444c8502a5c0a22c2d4d8983102d47e98d08990a37634444434f6b1a2232127783421534e132d8d10000000041054222e50707038,
    0xaa3222642acd51910a61556a8c88506aa963443888559b130622c2aad8983110d551d8427102a06e5283501503ad4223442d0566211a056a2b88185a09e15c2144c14deb1a2232827858ca11a053784888a434e1cad8d10000001003054222e50708058,
    0x58d10d1818219a2208c6c096344388856eb1a21a842b2b94140a7143696a085309f75380c6505aa8a82d02e2998ac22c1525acd8d10000000041056212c40687098,
    0x163443460609b1a21a222ffd8d10d42159ac6886888ab96344468851095a05460a86a74c05a816d6c6888d109fb518c44c15adb1a22321279006a4c332354d8d10000000041056212c4c6860b8,
    0x16344346060a668893302ffd8d10d42159ec6886888ab76344468851195305460aa6274c05a816d2a85888b09cd598846885acae10a32826dd883313213405468ac43224cd8d10000001003056212c4c6870b8,
    0x16344346060bb1a21a2230058d10e2215bec6886a10ad16344344455eb1a22221a85394a0d181406c68888869ef634446884f6b1a22321279842322171a54d8d10000000041056212c50686098,
    0x16344346060c66889a3030058d10e2215c2c6886a10ad36344344455d7282a14c285394a0d1813fe96a085309ef5c40c4584f0a9c063282d5d8c23132133c54680f4b224cd8d10000001003056212c50687098,
    0x19a2250b0c0b63443444601b1a21a842b558d10d11157ec68888b0a172b40a8c150ab1a22344281d8d111a213fac68888869f14c68465051ab1a06340a79066a40431d4cd8d100000000410562130446860b8,
    0x58d10d18180ec6886888c056344350856bb1a21a302b0d8d10d111582c68888b0a18e5283881502b1a2222c27d58d11110d3e698d08d10a376340c6884f5b1a22340a78822382a69132d8d10000000041056213050687038,
    0x163443460607b1a21a2230258d10e2215c6c6886a10ad963443444562b1a2222c287d8d11110d436c68888869f7634446504f4b1a06340a798622221b1d4cd8d10000000041056213244686098,
    0x2c68868c0c0d63443444605b1a21a842b6d8d10d181592c6886888ac763444688512b1a2222c2875463113216bac68888869f9634446504f5b086a260a68822262351135d8d1000000004105621324c687038,
    0xb1a21a30309d8d10d111842a3188990bdd2b40a8c153995305460a89ca990a321416c6888ca09f1518c42c25ada5c0a340ad284340f336b88d8d10000000041058a12c406890b8,
    0x58d10d181852c6886888c1f63443508576b1a21a222b9bb084a32180ec6888886a095464461151fb116234426d041d1697224cd8d10000000041058a12c50587098,
    0xb1a21a3030ad8d10d11183ac6886a10aef6344344457295a05460a9bd8d111161416c6888ca09f36260c68151fa9c221612cf854317172254d8d10000000041058a12c50686098,
    0x163443460616b1a21a22306d463113217b6a3188506bc52b40a8c853eb1a2222c28358d1119413eac6888c849ef4b8146885a9b016a260a6d844506b72245d8d10000000041058a12c50689038
  ]

set_option maxRecDepth 4096 in
private def certLRLRLLR : BTree :=
  .leaf [
    0xb1a21a3030958d10d111846c6886a10af163443444574b1a2222c289cad02a3054d2c6888ca09f96260c68851ca9c06141acf8622a2151d4cd8d10000000041058a13244686098,
    0x1518c4298613a8c62141b0b5463113057bea3188506bd32b40a8c853ab1a2222c28a546310b416bac6888c849f74b8146885a6b016a260a6e0362a0350b46d8d10000000041058a13244689038,
    0x58d10d421866c68868c0c3163443444617b1a21a222babb084e14181ac6888886a0f542c44c84e0aa32234428e0ad48014e568d8d10000000041058a32e44588098,
    0x58d10d181896c6886888c3d2a60a70857f953053842bb29416214da1a56885190acaec2808d15ceae10a3052700445b046624cd8d10000000041058ab2c407070b8,
    0xb1a21a30313d8d10d111872c6886a10aff6344344457a761094642e92b0b06341795ca1150b0c694a624458526a5382109a91841c1697224cd8d10000000041058ab2c50587098,
    0x163443460626b1a21a2230ed8d10d421602c6886888af72b40a8c856a56160c682f14ad10a30557296848d109fd626444c8523b1a22340a7b875414132368d8d10000000041058ab2c50589078,
    0xb1a21a3031458d10d11186ec6886a10b0363443444579761094642e8b9422a1618d5585831a0bcd5c2146504e5ac18a205a6e8505ac331a4658d10000000041058ab2c50707038,
    0x163443460629b1a21a2230d58d10d42160a54c14e02af2ec2128c85d095a214642b3ab0b063417a2b8428ca09cd5181c2985afa5a8222c27d5811713213c454ec6013224cd8d10000001003058ab2c50707078,
    0x163443460624b1a21a2230fd8d10d42160ec6886888af92b40a8c85665610cc682f4cad10a30557e968488b09f3626444c1525b1a22340a7d84ec0c131568d8d10000000041058ab3244589078,
    0x163443460623b1a21a2231058d10d1815fa54c14e02af92b40a8c856d5610d460af7cad10a321586a8588d109cf518c42985aeb086a340a67834454270aa5d8d10000000041058ab3248609038,
    0x163443460622b1a21a22310d8d10d1815f654c14e02af6ac21a8c85ed95a054642b24ad10a3215aec6818d109f5542c46814e8b086a340a68030588375131d8d10000000041058ab3248707038,
    0x2c6886a10c5d6344346062cb1a21a22315d8d10e22161ac6886888b0b63444688517b1a2222c28ad8d11110d422a85881a29cb546440d1522b1162340a6f0a542034e5a8d8d10000000041059222e445880b8,
    0x58d10d4218bec68868c0c5b6344344462ab1a21c442c3d8d10d111612c68888b0a2d2b40c60a545b1a22264284d8d1113213fac68888b09fb6260c611522a9c223212d08a622034ec54d8d10000000041059222e447060b8,
    0x2c6886a10c6563443460631b1a21a2231858d10e221626c6886888b112a60b8815865282e14c344bb0a11a2175a56888c84add4a6242d0524a5382141a928054743463a8d8d100000000410592c2e445880b8,
    0x1634434606332ea80a11adb1ad405461359570166209baa56410a34e9b1a223442845662119416ee3a5044469ff5464461152895941a8426784452c4b224cd8d1000000004105b212c407070b8,
    0x14a586540a62557034215bd74c41a8426bd8d10d111629d84266209e3598846505bab1a22321282354c0d0856d2a8c88ca0a572b2835084d0b1942344274854960471a46d8d1000000004105b212c50707038,
    0x2ea8222c29722e50e0296ecd6a08990a5c999438425bb363421682d9195a10a616cac6888886a309d30445852a8ea2222c29957111184542156608990a552b4444c8532b1a22340a84030066baa358d8d1000000004105b3242447060b8,
    0xb1a21a3031ad8d10d1118d0d6842e20b5f6344344458b52b20b50274d8d111a21456b3108c14c031d08a6605109584538426e022b08a722acd8d1000000004105da12c4c5870b8
  ]

private def certLRLRLL : BTree := .node 18 certLRLRLLL certLRLRLLR

set_option maxRecDepth 4096 in
private def certLRLRLRL : BTree :=
  .leaf [
    0x2b8886888b196344346058c31d41a8428c47422540d4d63a814606a6b2b08951853595a0518c29a8420753a6b88d8d1000000004105db040406890b8,
    0x163443460590b1a21a222c69b130444da48d8982226d27191518836978cd0a22c352812ca2169d68d8d1000000004105db05490a09078,
    0x22354b4235227282d181640d8986222d2b19a144586a68e909181aa780a5a2171a68d8d1000000004105db054a0809078,
    0x88d531a0d676344346059194a6214c2c81b1a08c61a6687118d10bf3191538506b38cd0a14c34cb94149c217e4616512946368d8d1000000100305db054a0988058,
    0x444ec2c26ad684a4c4c2c858d10d111638d8982a30d31191518986988cd0a3213568075d4350b50d8d1000000004105db05894a06078,
    0x21a9418d36190d4a0c69b0939417084b1d19a146426b48a90d1702a800a362172aa8d8d1000000004105db058a0886078,
    0x21c54b8836310e2a5c41b16c68868c0b1f294c468159c3634138435d51132e221569c22a8ca0d8ce11546506c58cd0a34435d45416a32156860ec12c55929d8d1000000100305db058a0988058,
    0x111aa5a11abec6886a10b24889597105993626044cb4f50e231a057f2322a3130d3d11a1c6816af6a910b422fe006512a6a16558d1000000004105db15694809078,
    0x446ac6886c0b1a21a842c997604e141644b9424e02b346c4c18986a236260c4c350d0e231a217fa322a3130d45191518986a188d0e344360354891a217f85a6012a6a16558d1000000100305db15694a09078,
    0x22354b50358911aa5a81ac139416a10b265ca1270859836261c44351d0e231a217f6322a7110d7f11a1c6886b28e90942c2aac7484a1615505a6012a6a16558d1000000100305db156a0889078,
    0xae221a302cb57110d031656c6886a10b2d63443444595b1a2232128c4742311614f2a8c88c22a8f2b08c4c853cb1322340aa38061743aab88d8d1000000004105db242445890b8,
    0x163443460636a5381c21345d8d10d42165ec6886888b28ec2842d05b28e84622c29ed29c0e2059c6a8c88ca0a91546446505469584626429ccad0313215143a414246e5a8d8d1000000100305db242446890b8,
    0x1113ad031ae2c6886a10b396344346059935c419883639ad40ca81b12222b7022d6b19a144c86a88e82a205aa90065b03a8b68d8d1000000004105db256948090b8,
    0x22275c0535e15446e221665ab0168c0b31634434445983634216834e1b1a10b41a6e222b7022d7919a142c269c8cd0a16134d806cb0348b68d8d1000000004105db256949860b8,
    0x1113ac889aac889d6444d55414e3881598b1a21a222cd1b1a11a21a76222b7110d5919a146426bb8e82a22c2a9806582b48c68d8d1000000004105db258988860b8,
    0x22275c443609113ae205b06c6886a10b37296828c859394b41460ac99b1a11a21b04d8d08d02d834c4c3888559a6261c40aacc4456e221b06222b7102d8319a146886c18cd0a340b60c5486e2215662a437102ab225a4362a70a50d8d1000004010305db258989880b8,
    0x2ec411622691ae208b8134ac6888d10a316328388851831d41a8428c474a0991134a3a8868889a52b2826604d295a21a30269010ba1676388d8d1000000004105db540406890b8,
    0xb1941a8431c58d10d1818e2c6886888c6ee83128c84f4b1942205a99ba214a1613d2c6888886a675c08c05a5aaae2060652d5041c641b624cd8d100000000411911c2c40787078
  ]

set_option maxRecDepth 4096 in
private def certLRLRLRR : BTree :=
  .leaf [
    0x16328388863fb1a21a8431fd8d10d1818f2c6886888c76e90a46505ab74a121682d5ba621110d352b11185069a95c08c2d05abae2063282d58a144416e5a8d8d100000000411919d2e44588098,
    0x1634438886419414da80b1d58d10d1818f6c6886888c752829c4c15199486a22c277ca983106537a50538816a372a6444c14d5b016a221a6ad8d11132146ec21a88b09bd6260c4194efb1a22221a8c88112c34a531d8d100000000411919d2e44786098,
    0xb1941c4432058d10d421902c68868c0c7d634434446399486a22c2783a0c51a053da52c285309e0e88544c14f674446260a6fd66211a0537ec41985309e15a3044c14f6b130622c27856a111a053d857480a226b7158d100000010031919d2e44788098,
    0xa9c0622c2a854e110a0d542c6818530aa163444443550b1a06141a93d8d11116149ec6888d10a436340c29851db1a22221a8e884321a76c88d8d10000000041193a12c406890b8,
    0xa9c062642ab54e11116156aa7018816aa56340c4c855ab1a2222c2ab58d11110d54aa70188b0a55634444c852aa9c0630528cd4e031321482c68888b0a416344444351eb1a2232128c828582ba912e58d10000000041193a32e44789038,
    0x16344346064eb1a21a2232358d11110d575530311a2ce15380c65051caa32210d2ce8b1a601525acd8d10000000041196212c40687098,
    0x58d10d181936c6886888c8f63444458562b1a22221aaf58d11110d4d6c68888b0a595384468851eb1a2232128e081342975c88d8d10000000041196212c4068a098,
    0x58d10d18193ec6886888c915c2840d15ceae142109aecaa60663419b2c6888886a6d5c40c21359eb11623442770d1d601aa64cd8d10000000041196212c40787098,
    0x58d10d181942c6886888c8b6344445856395305460a9e58d11110d4d254c85190a59518c44c14e1b1a2232128e85050eb3224cd8d10000000041196212c4c6860b8,
    0x2c68868c0ca563443444643b1a22221aadaa60623459ca21592e20b175c2146505a69414d380a998563a0171a46d8d10000000041196212c4c687038,
    0x58d10d18194ec6886888c851d08c4196349530546429eca982a3054da56885182a09598846884e0ae10a3282d2d883313213b85528ac33224cd8d10000001003196212c4c6870b8,
    0xb1a21a30328d8d10d111912c68888b0ac96344444355cb1a223442a158d1111614b6c6888886a4753844688520b086a260a6d040d22b72245d8d10000000041196212c4c68a038,
    0xb1a21a30325d8d10d11192ac68888b0ac12a60a8c8535b1a22221a9bca990a3054baa31889829c94c6846505a5b1a06340a8e874254431d4cd8d100000000411962130446860b8,
    0x16344346064cb1a21a22324d8d111161586c6888886abf6344445853895321464297d29c113053e6c6818d10a414c6846505a6b1a22340a8d035a40470b46d8d1000000004119621304468a038,
    0x58d10d421982c68868c0cb55c28408b648ae14214c2ed58d1111614edd3107084b71598846424e4aa3221682cf042c1b1ae568d8d10000000041196232e44588098,
    0x2c6886a10cc36344346065bb1a21a2232ad8d1113215b2c68888b0ad16344445853cb1a22221a9cd8d1113214bac6888886a496344465051fb1a2232128f02a5803a9131d8d10000000041196232e44786098,
    0x2c6886a10cc56344346065cb1a21a2232a58d1111615a6c6888886acb6344445853d54c0dc44338ba620e2056ee96a08982a4d546442d05a0a9c0634428fd8ca11a05464660d10aa6b7158d10000001003196232e44788098,
    0x58d10d42198ec68868c0cb363443444656b1a222642b6d8d11110d59ac6888d10a876344445853ab1a22264297d4631194139ec6888886a4b63444650520b086a32126f0214a136a135d8d10000000041196232e4c787038
  ]

private def certLRLRLR : BTree := .node 18 certLRLRLRL certLRLRLRR

private def certLRLRL : BTree := .node 36 certLRLRLL certLRLRLR

set_option maxRecDepth 4096 in
private def certLRLRRLL : BTree :=
  .leaf [
    0x58d10d421992c68868c0cb163443444657b1a2222c2b3c742313058d6c6888d10a88a981b88867374c41c40add566211a2139ab3108d029cb5c2146815a9b1066344278588331a213bc5668882a4b6a58d10000001003196232e4c788058,
    0xb1a21a8432fd8d10d18197ac6886888cbb634444c856bb1a22221ab54a982e22150ac68888b0a7d63444688530a8c62308a74529c118293fa98d08d10b535380c650520b1a2232128d8aa120369531d8d10000000041196233048787038,
    0x297108426a7f6328428353fb1a22221a9f842c111d2b68d8d10000000041196264040608098,
    0xa5c4222c2a5d2e21110d52ac6508530a8363284283540b1a2222c2a0d8d11110d50217508d02a314b884681521b1942260a8f58d111a05478660d062d4b7158d10000001003196264644788098,
    0x2c6886a10cd35c284298660ae142045b27d70a11a2175ab8508530bb763444688549b1a2222c2a358d11110d4c6b31085069d1546440d15a2b1162340a778a622034d570d8d10000000041196a22e445880b8,
    0x2c6886a10cd563443460667b1a21a2233358d1113215c6c68888b0adf63444458547b1a22221aa2d8d1113214cac6888886a4d63444458522b1a22221a90886a20355478d8d10000000041196a22e447060b8,
    0x2c6886a10cd763443460668b1a21a22332d8d1111615c2c6888886add63444458548953063212a34ad11190942296a08982a49546442d05a3a9c0626429158c231a214644a582828e5a8d8d10000001003196a22e447080b8,
    0x2c68868c0cdb6344344466cb1a223442c258d1111615d2c6888886ae52a60a8c150b68d819882dad29c10b413e6c6888c84a47538444c8519b1306340a7a081322955c88d8d10000000041198a12c4068a098,
    0x88b1c45866e8856610d29dd8d111a21616c6888990aeb6344444357370529950285d8d11110d532a8588832b5f546446115abb032a264268841d2297224cd8d10000000041198a12c40787098,
    0xb1a21a8433958d10d1819c2c6886888cdf63444688586b1a2222c2bb2a6071a0553143582988a53542c44c85acaa3223442d501543414e568d8d10000000041198a32e44588098,
    0xb1a21a84339d8d10d1819c6c6886888cdd63444688587b1a222642bc58d1111615de54c17022a20e0a5340c51295321c40a81d29c113053fac6888ca0a4b6260c6114f6a9c06205a8c8aa160329531d8d10000000041198a32e44786098,
    0x58d10d1819dec6886888ce96344444357974c08b882ed4a9829c05575d3102e20bbb2b4428c8575ae10a3052d60a5c0823254cd8d10000000041198ab2c407070b8,
    0xb1a21a3033cd8d10d1119d6c6888d10b116344444357a54c0cb882f1ca9829c0556dd3104e10ba74a62421a4f7a538222c27e8505b016624cd8d10000000041198ab2c40787098,
    0x163443460678b1a21a2233b58d1111615f2c6888886af6a981a7015ee95305380ab1ca9909c21582c4c189829f363444688524b132226427e0d5314172668d8d10000000041198ab2c40789078,
    0x40c7417134535418d111b09aa446818d846a8c15186eda1c4632828e864541a3644cd8d10000000041198ab4a40707078,
    0x2068d2138b18e505380a6c36a831a22361b9484e109b0daa446818d872b4418d058ca5c42168290811d4297644cd8d10000000041198ab4a40787078,
    0x81a359502cb40d1ac285651ca0a70a0d90d50634606c572909c28362b5488d181b2256507110b2d2b283881594a5c42141a8f080a6833556658d10000000041198ab504458a078,
    0xc446b2a063640b95988345b5418d181b19ca0a70a0d8ed52234606c972909c283624aca0e22165e56507102b2b4350c688520b184634429358d031a214905acc02231ba558d10000001003198ab504470a078
  ]

set_option maxRecDepth 4096 in
private def certLRLRRLR : BTree :=
  .leaf [
    0xb1a21a84341d8d10d1819fac6886888cf963444688589b1a2222c2bfaa6071a05791d3108c84bab4a6242d04fba5382141a7e0b0350266568d8d10000000041198ad2e44588098,
    0x58d10d421a0ac68868c0cff6344344467db1a222642c1d8d111161602568170a0b0f2a60c61157195322340ab7cad10e109612c4c18c229fd626446814fdb1a2232129308427432948cd8d10000000041198ad2e445890b8,
    0xb1a21a8434258d10d181a02c6886888cf763444458581953063212bfaa6071a217a9d3108d02bc15c2146505afac18a221a69811a301ae346d8d10000000041198ad2e44708038,
    0x58d10d421a16c68868c0d036344344467ab1a2222c2c14ad10e10962254c18ca0ae0e98146815db74c423442f0cad10e109616a30389909cd5181c4c84e5acc42340a74581171a21354485d4022e3a8d8d10000001003198ad2e447080b8,
    0x58d10d181a22c6886888d0e6a6215185ae7152084e274c62a2507142ac6888d10a8d542c46116719432938427685ab20472a4cd8d1000000004119da12c4c5870b8,
    0xb1a21a30344d8d10d111a19d8426a109f96344444358bb1a223212a6550b118459cec6888c84a6d296135084eeb1a22340a99855960431a46d8d1000000004119da12c4c787038,
    0x19b028116ac4e5214053562a5c423282b158d111a2152aa8588c84c6f1521c40b637b19423442b10661102b2b68d8d1000000004119da640406080b8,
    0x19b028d10abae521465055da5c423282aed50b11a218eea8588d10c736344464253fb19423442ae8a991442a266d8d1000000004119da6404c608038,
    0x336051a21579ca428ca0abce5444688527a5c423282af58d111a2152ea8588d10c7d542c468863cb19423442af58d03194149c534207456368d8d1000000100319da6404c6080b8,
    0x19b028530ad8cd8140995657290a14c2b8b948502655ba97108d10ae34b88468156eaa16232831c4350711618e2c6888c84a816328468856cb1942340ab282286a355131d8d1000000004119da64644788038,
    0x336051a215a59b028d02ad0e52146885707290a340ab7b95111a054aa97108d10ae14b88468156faa16234432058d111941506a8588d10c7f63284688569b1942340ab454e031a054a84700a7230b6ad8d1000000100319da6464c788058,
    0x103630d42cfd634444c85945610c88d33a529c0e14184aa8588d02c85546446815ceaa322340ae60829ac169c88d8d1000000004119db04040609078,
    0x206c6ca819d5d8424232c4ae505310a6cea5381c2830ad50b11a0590e97108ca0acb1d40c2c2687a8b81c282f487290214a368d8d1000000004119db0404060a078,
    0x40d8d380b3dbb014846586dca0a6214d9663a81710508a5a81c40b2f550b11a0592ea8c88d02ba3622c3888560b13223442858a604c265d88d8d1000000004119db040406890b8,
    0x206c71a059f2c6888990b2aec05211961c72829885366d50b11a05942a8c88d02baf622c3888563b13223442878119941aac68d8d1000000004119db04040789078,
    0x322c4d111899ca426a10da8ec21231862268d81a222ded50b11a0595ab8888d10bd9622c388855cb132234428500e96294a388d8d1000000004119db0404c58a078,
    0x1916208c6c3eac059518677a5381c28308d50b11a2195ea8c88d10bb34b88461155d88564a11aa607290214a368d8d1000000004119db0404c606078,
    0x64589a3030eb9484d421b55ca426a10d98ac6423185b7aa16234432c529c0e14183a97108ca0ad3546446885daa8b81c282f14a9828c6142c5701a214a368d8d1000000100319db0404c60a078
  ]

private def certLRLRRL : BTree := .node 18 certLRLRRLL certLRLRRLR

set_option maxRecDepth 4096 in
private def certLRLRRRL : BTree :=
  .leaf [
    0x64588a81b103b0848c618814ac86a10c674b50388165faa16234432fd2e211a05586c4587110ac32a60a31850a8c544a81a850468b446624cd8d1000000004119db0404c6860b8,
    0xc1b135016217610918c310b9484d421b2cc5586620a63542c468165da5a81c40b2652e211a055aec4587110abf595038815d0b1322344286042416325a46d8d1000000004119db0404c68a038,
    0x322c5110d891ca426a10da4ac219518676aa162344331d71111a057aac4587110ac96264468850db1a223442a60429ac171a50d8d1000000004119db0404c786078,
    0x2c68868c0d1488b1968467cb1a222642cb2b086cc41a00d7106604a59542c4688645aa3223442e68829ac169c88d8d1000000004119db04644589078,
    0xa8c6142c2c6222c65c099ed58436620cf76344444358c35c41a84299550b11a2192a96a07102c95546446885d2aca81c40ae9012b3417134658d1000000004119db04644689038,
    0x16344346068b4458e141b3cbb084cc418c9580b6222d054a70388162faa162344329475030b41a2297108c84add517038815ef705299422880b086834552e58d1000000004119db04644786078,
    0x294e070a0c6c88b1c688683b1a222642cbab086cc41a05d80a6620c6062ac468852faa162344329d29c0e2058b6a8c88d10bb1546446885d6a8b81c40af738294e2214484742a1a30d8d58d1000000100319db04644789078,
    0x1832a0d42d9ec1b1046361a5602da80b421aa30c445412a8588d10cb35c4446815eb54c0e0652a60aa102971a94d8d1000000004119db0464c606078,
    0x1836288b0c52c19546886d05602da84342ab086d4219fd58c86a10b75542c4688664a5381c40b1552e2119415c2a8c88d10bb7517038815edacc41c28288ca982d4214405742a3230b7158d1000000100319db0464c787078,
    0x1634444c859866c0a340ac81aa30428da34d5182146d191835188368f68d1222c2fd00ecb0148b68d8d1000000004119db0549098a078,
    0x438a888b691b1a222642ccd8d11110d634d71045c0d2ce0a526605f88e90a16134a016516170a68d8d1000000004119db054a0809078,
    0x21c54346348356031321660d5186142d2119a1222354e8852ca0e2a700ab74170a50d8d1000000004119db054a0986078,
    0x438a97106a794a6214c2c69aa30ca81a9e951870a0aa31035a8586a78cd091702a8c74851321a9c5ce012956368d8d1000000100319db054a0988058,
    0x87158506d3f634444c859a4e50542c2c758d11110d638d5183130d3f1835189869f8a90e141b4f80ecb0148b68d8d1000000004119db0589480a078,
    0x851d3184d35634444c859c4e50622c2c858d11110d640d71085a0d35103598d069a8e90a16134d012b62a74c88d8d1000000004119db05a94809078,
    0x21475a8435cd8d1111616453b016a02b326c6833106c93634198836450e231a2155e206b70a0d6f1035b8506b68c52a2642ab474851321aa44c6817445c68d8d1000000100319db05a949880b8,
    0x10a3ae141af8851d70a0d7a9ca0c4c8593b1a2222c2c9d8d11110d648d7108d10d7c6b8846886bda5461c442ac440d6e221afa206b7110d7b11a1b8505588e90a32835f474851941af4486816265a68d8d1000000100319db15a988890b8,
    0x58d10d181a6ec6886888d246b4203135ac88564c68344d50b11845792c6888c84ab75a8438885f8b1305c40aa70ae32014a5acd8d100000000411a0212c40687098
  ]

set_option maxRecDepth 4096 in
private def certLRLRRRR : BTree :=
  .leaf [
    0x58d10d181a72c6886888d266a62111a5adacc41c442ead8d111a215ba3a118434c695a8438885fab1a223212a70ae18022a5acd8d100000000411a0212c406870b8,
    0xb1a21a3034d58d10d111a5254c14e029c72a6427084d7b1a223442c258d11194157ec6888c84ab96340c681552b1a223212a7889a201b5c88d8d100000000411a0212c4068a098,
    0x58d10d181a76c6886888d2aa9819518523b1a223212c5d8d111a21616a8588c22bd15c40c60a5f69422d38428d00d2341b254cd8d100000000411a0212c40787098,
    0x58d10d181a7ac6886888d22ec2135084fab1a223212c556620e029742b8508ca0bb75c40c6505fc95065a8426d84290eb3224cd8d100000000411a0212c4c5870b8,
    0xb1a21a3034fd8d10d111a3e56816a029c52a6427084d6a8c61c40af158d111a215bec6888ca0ac16260b881553b1a223212a804290eb3224cd8d100000000411a0212c4c6860b8,
    0x58d10d181a86c6886888d1b10ac98d0686aa1623282f558d111909576b5087110bf36260b88855474850285ad5042b06972245d8d100000000411a0212c4c687038,
    0xb1a21a3035158d10d111a31d8426a109f0ac2c23184d7acc41c442e5d8d111a215c2a8588ca0bd76260b888555ad421c442fb4a832d4213705541ac33224cd8d100000010031a0212c4c6870b8,
    0xb1a21a3035058d10d111a39585846309ad63444642572b1a223282b0d8d11190957ac6888d10ab56260b88855794869a80a768333a0270d45d8d100000000411a0212c4c68a038,
    0x58d10d181a8ec6886888d20ec2135084f9b1a223212b9d70a11845766b8818ca0bfb2a0cb5084dab1942344299842b06972245d8d100000000411a0212c4c787038,
    0xb1a21a3034c58d10d111a5e54c14e109c32b40b5014e0a8c61c40af4d8d111a215c6c6888ca0ac76260b88854fb1a06340aa80751a0431d4cd8d100000000411a02130446860b8,
    0xb1a21a3034cd8d10d111a5a54c14e109c963444642574b1a223282b258d11190958ac6818d10aad6344465055194169380a77032ba0270e45d8d100000000411a021304468a038,
    0xb1a21a8435458d10d181a9ac6886888d4a6a6218d05ae35380c41a6bd6620e10974eb8508d10bad542c46885e5ae2063282fc01618822e568d8d100000000411a0222e445880b8,
    0xb1a21a84354d8d10d181a9ec6886888d48ec2138504fcb1a223212bad50b11a2179ab8508d10b9d5c40c6505f974189421a7a01638416a545d8d100000000411a0222e44788038,
    0xb1a21a8435dd8d10d181ad2c6886888d5a6b4242985af35a8216126b58d111a2161ab3107084ba5542c46885e3ae2063282fd0aa22016e5a8d8d100000000411a0232e44588098,
    0x58d10d421af2c68868c0d6b634434446ac95306308a72cad03182939e54c88d029b163444688587a8c61c212f758d111a215aac6888ca0acd63444650553b1a223212a9032c60349131d8d100000000411a0232e44786098,
    0x2c6886a10d7b634434606b6b1a21a22355bb0850a613f6b3107102bc1598838815dd8e84616831ad8d111909596b5087110bfd634446505547418a141a7b032c60349131d8d100000000411a0232e44788038,
    0x58d10d421afac68868c0d6f634434446aa953063282732a6071321495d3108d029b3598838885e1acc41c40aefd8d11194159ea8588d10bcf63444650555ad421c40afe4a1171a2146c574550224b7158d100000010031a0232e44788098,
    0xb1a21a8435fd8d10d181acec6886888d5ce98846504d7acc41c282e8d8d1119095dab8508d02bb55c40c6885fe74852221ad580a5441ae266d8d100000000411a0232e4c608038
  ]

private def certLRLRRR : BTree := .node 18 certLRLRRRL certLRLRRRR

private def certLRLRR : BTree := .node 36 certLRLRRL certLRLRRR

private def certLRLR : BTree := .node 72 certLRLRL certLRLRR

private def certLRL : BTree := .node 143 certLRLL certLRLR

set_option maxRecDepth 4096 in
private def certLRRLLLL : BTree :=
  .leaf [
    0x58d10d421b02c68868c0d65634434446af95a063282744a9911a21366a31870a0bdb63444642577b1a223442b5d8d1119095a2c6888d10ab1634446505569486a321277836460349135d8d100000000411a0232e4c787038,
    0x58d10d421b06c68868c0d63634434446b07610a340a7f2b0b11321362b3107110bbd598838815dcb1a223282b4d50b11a217b2c6888d10ab35a8438815fd9486a3282784a8331a21378574588224b6a58d100000010031a0232e4c788058,
    0x58d10d421aeac68868c0d73634434446b85610e2642932a6071161492a3187022bdf63444642578b1a223442b6d8d1119095b2c6888d10aaf6340c65055a9414e30528c88090e3a952e58d100000000411a0233048787038,
    0xb1a21a2236139485014d576971070a0c9d542c46425c0aa1623212df042d21171ca8d8d100000000411a0264040608098,
    0x1634434446c37290a029aaf52e20e141936a6608d10a811d08c4435c0b1a063282a8076110232b68d8d100000000411a02640406080b8,
    0xa9c21c0536152e20e14191aa8588d10b916328468153f5488c18d338072a1015636558d100000000411a026404c608038,
    0x2a7087014d86e52146505627294234429652e20e14191ea6608d10a831d08c6885c8b194234429ad8d111a21540578116236368d8d100000010031a026404c6080b8,
    0xb1a21a30362d8d10d111b11ca428530adf4b88388866aa5c41c40b32c7423116170ac6508d02a80a911b10a671b1a063442ad022875355131d8d100000000411a0264644788038,
    0x1634434606c6a9c21c21363b94850a615c1ca428530adc6b5035085bba5c41c44335d2e20e20599aa8588ca0b87542c46505c2b1942340a9cd8d111a05548570440a34b7158d100000010031a0264644788098,
    0x1538438506c9a9c21c21364394851a055c5ca508d02a5d4b883888668a5c41c40b33d8ca11a21506a8588d10b936328468853db1942340a9e58d111a055584645072b0b6ad8d100000010031a026464c788058,
    0xb1a21a3036458d10d111b1dca428530ad14b883888661a5c41c40b2a474231161716c6508c84a952a0cc4c1546b1a063442ab021068baac85d8d100000000411a028424468a038,
    0x1634434606c9a9c21c21362394850a615a5ca428530acaec2842d0508a5c41c4433152e20e205956a8588ca0b8f542c46505c5b1942340aa2d8d031a21548530510a6e3a558d100000010031a028424468a098,
    0x1538438506c6a9c21c21362b94851a055b1ca508d02a654b88388865ca5c41c40b2dd8ca1194152ea8588d10b9563284688548b1942340aa3d8d111a05568538318c6a2a5d8d100000010031a028424c68a058,
    0x58d10d181b42c6886888d9ea98195185ac5282d82a2c59ad408c613e2c6888d10b115c21460a5cbaa162308af380d2b01a654cd8d100000000411a02b2c40787098,
    0x58d10d181b4ac6886888d9aec2135084e45616118c27039423116162ec6888c84af35c2146505dfaa162308af580a97032a2acd8d100000000411a02b2c4c5870b8,
    0xb1a21a30368d8d10d111b39585846309c2a98c15035adb1a063212be58d031a215b2c4c17102af162643888572b1a22340aaf06a2141b2368d8d100000000411a02b2c4c58a078,
    0xb1a21a30369d8d10d111b3256816a029f0ac2c23184e4b1a223212bdd8982e2055dec6818d02ac563444688568b1321c442ba04e3141b224cd8d100000000411a02b2c4c786078
  ]

set_option maxRecDepth 4096 in
private def certLRRLLLR : BTree :=
  .leaf [
    0x58d10d181b52c6886888d96ec2135084e35616118c27158d1119095eab8428ca0bb9542c46115ecb086a340a7484282e971a4658d100000000411a02b2c4c787038,
    0xb1a21a3036ad8d10d111b29d8426a109c4ac2c23184e3b1305c40abd57085194177ac4c17102ae763444688569ae1423282ecca832d42134454e3a01b224cd8d100000010031a02b2c4c787078,
    0x1032b45c0ce8e521310a6cc8e84616134352e20e141952a8c88d02c9154644681646b1a223442ba00b6a232a568d8d100000000411a030404060a078,
    0x191624c88da2ec0523186234cca0a622db571111a21866a8c88d02cb72a0ca31850db1321c442af00ae7442a388d8d100000000411a030404c58a078,
    0x322c49981b39ca0a6a10d9cac2c23185b9a5381c282b952e20e141972a8c88d10cb95464468865a9506518c287d8d111a215c85681a21aa368d8d100000010031a030404c60a078,
    0x306c51909b4d580b2a30cf0e50535086cdaa322340b30d71111a0585ec4588d10a1d62643888562b1a223442b9852901971a50d8d100000000411a030404c786078,
    0x14a703850594444ae16133bab086c4459fdd80a6222c611d08c2d0689aa322344327d51911a2193a97107084ccb63444688578acc41c212ee89487034552e58d100000000411a0304644786078,
    0x1832a09c2c3cc1b106626ca5610da80b401a9c0cc4141ea8c88d10cab5c444681618b1a22340abb0aa101971a94d8d100000000411a030464c606078,
    0x183628ca0daac19544c86255610da84340ab016d421a0958586a02b794a703881584aa32234433152e20e1419a2a8c88d10cc12a0cb501512acc41c282ef58d111a055dc5702a0a30b7158d100000010031a030464c787078,
    0x21474b1137ab9484c429a48d6a005c4c8b1d0542c2692a5c41c0532281a6b03462acd8d100000000411a0304a40587098,
    0xa72981a6eb72909885349b9484c429a30d6a045c0c951d0542c268da5c41c2833301a6503a654cd8d100000000411a0304a40787098,
    0x2c6886888db31d2142c26c4729098853489ad408b819263a0a8584d1d4a8c388862d5488ca702f10620b2aa6368d8d100000000411a0304a40788098,
    0x4458c22e3741a9c00b898623a0a8990d4f5c444688618a5c41c053230560d033624cd8d100000000411a0304a4c587078,
    0xa72c4196e672909a8434cab0b08c6191558584630c84d50638886c8a5c41c053238560b032624cd8d100000000411a0304a4c5870b8,
    0x1ca0a6a02daea521a7086a35616118c3222b0b08c6190e2a0b8d10d7f4a8c384260e950651702af81ad98225b88d8d100000000411a0304a4c5880b8,
    0xb1a21a2236c2b0b08c6191d58584630c8d5464468165a950651702b100ad82c29b88d8d100000000411a0304a4c58a078,
    0x81ae04e16e235380171316474151321a99aa0c7102d854b88388864b5488c1712f58570b4171a4658d100000000411a0304a4c687038,
    0x222c65461b91ca426a10d2cac2c23186535616118c32835418e221b263a0a8990d4b4b88388864c950651702b054606e1417a455a502b2624cd8d100000010031a0304a4c6870b8
  ]

private def certLRRLLL : BTree := .node 17 certLRRLLLL certLRRLLLR

set_option maxRecDepth 4096 in
private def certLRRLLRL : BTree :=
  .leaf [
    0x1634434446d75290d38434aab0b08c61932a8c88d02cc12a0ca2e0564acc09c212ec8131b4171a50d8d100000000411a0304a4c786078,
    0xa72941c6e472909a8434c2b0b08c61929aa0c7102d874b883850667701a9031b1a0570b4171a4658d100000000411a0304a4c787038,
    0x1116388b0dcce52135086975616118c325c74151321a92971070a0cd15c444688617950651702b1d8d031a215d055a1019b2a4cd8d100000010031a0304a4c787078,
    0x2c6886888daca521a70869d5616118c324c54171a05aba95187110c552a0ca2e055c950651702ad842d61970a4658d100000000411a0304a4c788038,
    0x58d10d181b8ac6886888db4a521a3186a15290d18c3501a9c063098562a0b8530d431505c2986a0a5461c2130a872890225368d8d100000000411a0304e445880b8,
    0xb1a21a3036fd8d10d111b6d4a434e02d64a521a7016b05616138432cab0b09c2195e2a0b8d02d7b4a8c3811614a8c0dc052f38360b4271129d8d100000000411a0304e4c6060b8,
    0x23a428990dbd1d2144c16dd5290d384360a94869c05b0158584e10cb0ac2c27086568a82e344360c54171a05b02a8c88d10cb154644688656950654642b558982e2215a8332d02b4993158d100000010031a0304e4c6080b8,
    0x58d10d181b82b8818886dbea521a7016b95616138432aab0b09c219522a0b8d02d6d4a8c381161995065460ab2822c61c7512a58d100000000411a0304e4c60a038,
    0xb1a21a30370c74851305b814a434e02d74ac2c270865c5616138432dc54171a05aeaa8c88d10cb95464468865b950654642b658982e2215b060698345598d58d100000010031a0304e4c60a078,
    0xb1a21a3036ed7103110db6d4a434e10d58a521a7086aa56161380b2f454171a05aae95187022c5ce0352843635a8c0dc08af60328d4271131d8d100000000411a0304e4c787038,
    0x1634434606de72829a80b6fa94869c21add4a434e10d6aac2c270165f8a82e34435c551911a2198aa8c88d10cc32a0ca8c156db1305c442b4d8982e2215a0432d02b5192d58d100000010031a0304e4c787078,
    0x2c68868c0db8e50535016db5290d38435f294869c21af158584e10cbb1505c6886b18a82e344357d51911a21992a8c88d02cc72a0ca8c8567950654642b358982e2055ac432d02a71129d8d100000010031a0304e4c788058,
    0x2c68868c0dd7634434446e38e90a168362b9484cc41accd6a08584c9b1d0542d06a0a5461c213090161b4171388d8d100000000411a0305044588098,
    0x58d10d181bb022ec5016de0e52133106b6729099883583b0a0cc418b0d6a08584c9d1d0542d06a1a5c41c2132a8073b4345485d8d100000000411a030504458a098,
    0x8bb142c37b142569885bd5ca426620d6ee52133106aa35a821683299ad410b4194a3a0a85a0d374b883850659501ae328344d6604e14177c536200a71b8558d100000010031a030504460a098,
    0x1634434606e8b1a21a22373294869c05a9cd4e085a0c2f4b883811648acc09c052e70129619712b0d8d100000000411a030504c606078,
    0x1ca0a6a10dcd634434446e45290d380b549a9c1034583e2a0b8d02d674a8c38506115488e0652f20166b4171285d8d100000000411a030504c608038,
    0x58d10d181ba6c6886888dcae52135016ba56161a843332b0b0d421995aa0c7102d8b4b88385065b95066260ab70064623a5266d8d100000000411a030504c60a038
  ]

set_option maxRecDepth 4096 in
private def certLRRLLRR : BTree :=
  .leaf [
    0xb1a21a3037539414d405ba5ca426a02d72ac2c350866856161a84333c74151305aa6971070a0cb95c444681619950662642b8d8d031a055e0606d82c45b8558d100000010031a030504c60a078,
    0x1634434606e772829a80b72b9484d405ae158586a10cd6ac2c350866a6a831c44363474151305aa297107110cbf2a0cc4c8570950662642b7d4606e2217bc4843a2ba5285d8d100000010031a030504c68a058,
    0x109ca6341a82c4c87110b1f296832a0591953211702c71ad410b41a8298988d10bf6e11546885fb8852cc68350474150b41a8059430e174a88d8d100000010031a03054a0888098,
    0x8195a60c67a444ad32233ebb084a3218a1ca4270a0da8999426445bbaa162308aee5711119418baa8c88c22ccf622c4681510b1321c40ab780a97416a388d8d100000000411a031424458a098,
    0x1912a8c14c628195c60a67d76109464313b9484e141b4ac6888c84b2b542c46505e0aa322308b355711118458aec4588d10a2562643881571b1a22340ac28b107016a354d8d100000000411a0314244786098,
    0x1634435086ed60ca8b11318a225658899e9580b7102d096344464259635a81c28297550b11a2177ea8c88d10ccd5c44468162cb1a223212c308a901969c88d8d100000000411a0314648606098,
    0x14a703888597444ae328342b065518458c9580b7110d0b6344465059776109c40b191ad40e2214c2a8588d10bc34a70380a587aa322344335d2e20e1419aea8c88d10cd36328464254dacc41c282f0d8d11190961c3d418114d474d8d100000010031a0314648787098,
    0x58d10d181bc2c6886888ddee52138506a37614146430a1ad405c099523a0a8ca0d654b88380a660958454642bb80a96196a4a8d8d100000000411a0314c4458a098,
    0xb1a21a30378d8d10d111bb9ca4270a0d3d1d2146116c735a8138432ec74151941abea8c88c22cd2a911a7085edacc09c212ed8151b416a350d8d100000000411a0314c44786098,
    0x1634434606f240d71a84378b9484e141a89ca4270a0d386b50270865e8e82a328358c74151941aae97107110cd75c44465062b5488d3842f758d031a2161038a90196ac88d8d100000010031a0314c44788098,
    0xb1a21a8437ad71031161bc2b8818886de2e52138816bf8e90a340b641ad4119419863a0a8d02d814b88381164facc09c052eb00b1b4169c88d8d100000000411a0315048606098,
    0x58d10d421bdac68868c0de9634434446f372909c44360b9484e205af4d6a08ca0cc4ec28388162e8e82a344360c74151a05af6971070a0cc55c44468162e95845c40ac3d8d031a0561c38a902969c88d8d100000010031a031504860a098,
    0xb1a21a8437ba22c6d421bd911636a02dece52138886be72909c40b5f1ad411a21990d6a08d02cc91d0546886be8e82a340b5f52e20e22199297107102cc8e91146885e17488a340af0d6604e221786b3027102bc2238a918169ca8d8d100000401031a031504868a098,
    0x388d0538df163444688594b19422642ca550b11305a1e3a118506b99546446816878ea06221ae604d9011b2c68d8d100000000411a03a4040608098,
    0x2c6886888df163444688595b19422642cac74230a0d7363a818886b9b2b08b2a04e195a05a3027084d9011b2c68d8d100000000411a03a4040788098,
    0x58d10d181beab8888886df06b8844434d2b1a223442cb58ca1132165ac6888d02b191d08c2985d78ea0622c2eb856901171ca8d8d100000000411a03a4644588098,
    0x2c68868c0df7634434446f915c4626426fd8d111a2165ec6508990b2f4a8c28c16ed8e84614c2ec550b11321a223a8188b0bb15464468868895846264273cad031a2139c562a80a34b7158d100000010031a03a4644788098,
    0x62759423570ad42a1617dac6508990b34e1a116a06ae8e90a221afb00cc82a31aa8d8d100000000411a03a549c8080b8
  ]

private def certLRRLLR : BTree := .node 18 certLRRLLRL certLRRLLRR

private def certLRRLL : BTree := .node 35 certLRRLLL certLRRLLR

set_option maxRecDepth 4096 in
private def certLRRLRLL : BTree :=
  .leaf [
    0xc6a94c468e15a8622c2fbd8d111a21666c6508990b38a1a194e068e8e90a221afb816c82970a68d8d100000000411a03a54a0808098,
    0xb1a2234431cd8ca1102d6fac6888886b7d6328440b59db1a22221ace862c302b624cd8d100000000412d11c2c40707078,
    0x58d111a218eac68888b0be3634444435f0b1a22221adfd8d1111616c6c68888b0b4b634444435a4b1a22221acf042c111b6368d8d100000000412d11c2c4070a078,
    0x2c6888d10c77632846505c8b1942205ae058d111a21722c6888886b815c08c05a51cae20606528e062c119b624cd8d100000000412d11c2c40787078,
    0x16344468863cb1a22221b1bca833194172254c18d10b91634444435b0ac446029a8e862c119b624cd8d100000000412d11c2c50587078,
    0x58d111a218f6505a8c84be3634444585f2b1a22221ae0ca99119416c6c05a8c84b4b634444585a6b1a22221acf80eca2171a54d8d100000000412d11c2c50706078,
    0x2c6888d10c7d2845c60a637950663052e04a983190970256888c84b615988468851dad18222c28e56a1113214704728199b624cd8d100000010032d11c2c50707078,
    0x16344468863fb1a22221b1c58ca11a2172ac65088b0b8b634446885c9b1a2222c2e158d11110d6cab0a18506a415c08c298522ae20616828f888522b5536658d100000000412d11c324458a078,
    0x9414e340b1d4a0b519097cac68888b0be72a60c6505bf95a063212e0d80b5190969ac68888b0b4f6260c65059eb1a063212cf80ea42171e54d8d100000000412d11c3244706078,
    0x2c6888d10c812829c642638b194222c2e3ca8331909716c68888b0b872a60c6425c295a223212d9566211a05482c65088b0b475a304681522b1a2222c2d056a11130547c42e0c0a71da558d100000010032d11c324470a078,
    0x58d111a21906505a8c84beb634444c85f5b1a2222c2fa58d11116171ac6888886b89634444c85b3b016a3212d4d8d1113216a6c68888b0b51634444585a2b1a22221ad08a143034a374d8d100000000412d11e2e447060b8,
    0xb1306260afe589830a0d7e2c6888d10bf9634444585f8b1306141ada58d1111616d2970285069b74c6844584dbb1a223442d106453427224cd8d100000000412d3a12c4c6860b8,
    0x16260c4c85feb1306141afd58d111a217f6c68888b0bf3634444435f6b1a2222c2dad89830a0d6ae98d088b09b9634444435aab1a22340acf02c574232245d8d100000000412d3a12c4c68a038,
    0x163444688665b1a2226432a33444118d802c6888886b99054ca063533b18462642cf8115609522acd8d100000000412d6212c40687098,
    0x2c6888d10ccd634444c8655b1a2222c30258d11110d802c6888886b9b634444585b6b1a223212d5042b08975c88d8d100000000412d6212c4068a098,
    0xb1a2226432b58d11110d912c68888b0c0b634446885dcb1a22221ae5d8d1111616dea31889829ef538446814f2b1a223442d40225a2231a4cd8d100000000412d6212c4c6860b8,
    0x2c6888990caf63444443642668883312ffd8d111a2177606a921c4b17620cc4c859eb19423442ce870516972245d8d100000000412d6212c4c687038,
    0xb1a2226432c58d11110d90d9a224cc0c03634446885de95306340b43235c05a816f6b3108d10a475c21465051ab19423442d058ca11a2167853187423224cd8d100000010032d6212c4c6870b8
  ]

set_option maxRecDepth 4096 in
private def certLRRLRLR : BTree :=
  .leaf [
    0x58d111321966c6888886c8b63444458606b1a22221affd8d111a2177ec68888b0b71634444435acb1a22340ad20625a2270a45d8d100000000412d6212c4c68a038,
    0x58d111a2199ec6888990cb763444443647b1a2222c303d8d11110d73ec68888b0b73634444435ada9c22340a79883314971a54d8d100000000412d6212c50686098,
    0x58d111a219a2c6888990cb96344444364666889a303024a9831a05a1d9aa06540b6d4b5042984e1a9c0632827a58ca11a2167c57280c9b224cd8d100000010032d6212c50687098,
    0x1634444c865db1a22221b24d8d11116180ac68888b0ba3634444435d0b1a223442dd5463113053ea98d08ca09b75380c6424f2b1a223442d4832a40331d4cd8d100000000412d62130446860b8,
    0xb1a2226432f58d11110d92ac68888b0c0763444443601b1a2222c2e958d111a216ee94e089829c74c6846504dcb1a22340ad2811ea3270b46d8d100000000412d621304468a038,
    0x1634444c865fb1a2222c32658d11110d92d9a227084c0b634444585d3b1a223442de5463113213e294e089829c55380c6504f5b1a22340ad30d638027513358d100000000412d6213050687038,
    0xb1a2234433558d111321986c6888886c9b6344445860bb1a2222c2ebd8d11110d752c6888886b5d634446505aba9c06321279882a409b1d4cd8d100000000412d6213244686098,
    0x2c6888d10cd7634444c8662b1a22221b2758d111161832c6888886c11634444585d895306340b444ad111a058ce96a089829cf546444584f0a9c0634427b58ca11a05684622305271da558d100000010032d621324468a098,
    0x1634444c8663b1a2222c328d8d11110d942c6888886c13634446885e0b1a2222c2ead463113213eec6888886b5f538446884f5b1a22340ad38b1a6015512e58d100000000412d621324c687038,
    0x58d111321992c68888b0ca763444443652b1a2222c305474231909456c6888d10bc32a60c6816898a962321298d29c10b4139ab3108d02a4b5c21468151bb19423442d1d8ca11a056883360a4271a46d8d100000010032d621324c68a058,
    0xb1a2226433758d111a218aac68888b0c236344444360eb1a22221af1b2ac0cc416de94e085a09c7634446425acb1306340ad58a1360955c88d8d100000000412d8a12c4068a098,
    0xb1a22264337d8d111a218aec6888990c2f6344444360fb1a222642f558d11110d792a85888329f9546446114f4b11623442d38a1c8097624cd8d100000000412d8a12c40787098,
    0x2c6888990ce110aca21c53bb1a2234431658d111321862c6888990bd719a8221c507b11623442d20a1c8097624cd8d100000000412d8a12c50587098,
    0x58d1113219c6c6888886cd96344468862db1a2222c30958d11110d796c68888b0b7b4a7042d04e2a9c22161276811d1497224cd8d100000000412d8a12c50686098,
    0x2c6888990ce488b1b44466eb1a2234431758d111321866c68888b0c29634444c85ecb1a2222c2f3b2ac0d0316f2a8588c229fb546446114f6b1162340ad40a0a41b35485d8d100000000412d8a1324458a098,
    0xb1a22264339d8d11110d9b6c6888d10c5f63444458615b1a2222c2f458d11110d79ac6888ca0b5f6260c6885aaa9c06141a76813214951d4cd8d100000000412d8a13244686098,
    0x1634444c867ab1a22221b0d4a9831305a3256888d10d55026690a358bb022e2642d28a5c1423224cd8d100000000412d8ab2c40707078,
    0x58d1113219eec6888886c372a60c4c86ae95306260b46cad111a21aae56888d10d495c21460a523ac18a3282910305b026624cd8d100000000412d8ab2c407070b8
  ]

private def certLRRLRL : BTree := .node 18 certLRRLRLL certLRRLRLR

set_option maxRecDepth 4096 in
private def certLRRLRRL : BTree :=
  .leaf [
    0x2c6888990cf963444688630b1a22221b0e4a9831321ad254c18982d252b4446886a5a531210d2708a1c1497224cd8d100000000412d8ab2c40787098,
    0x58d1113219f6c68888b0c3f6344444361d95a06340b564a9831305a6254c88990d3f4b4244434e2b13222642d7842c189b2368d8d100000000412d8ab2c40789078,
    0xb1322141b1058d11116188256818d10d712a60c4c16b8953222643474ad111a05a3aa85888b09ef518c42834f7b086a3442d082c5cc2a5c88d8d100000000412d8ab2c485890b8,
    0xb1306141b10d8d11116188654c18982d5f2b40c68169695a22344357ca9911321a5aa30385069f5542c44584fab086a3442d10303b0266254d8d100000000412d8ab2c487060b8,
    0x12a60c4c16ca95a22340b654a9831321ac256888d10d61620cc6885a4b086a340ace88f50c1b1a4658d100000000412d8ab2c48707038,
    0x95306260b65cad111a05b2e54c18990d632a60c4c169095a22344358cad111a05a42a30385309f3542c44584f9b086a3442d1d88331a2169c46687423224cd8d100000010032d8ab2c487070b8,
    0x4a9831305b4ec68888b0c452b4446816cc953062643604ad111a21aca54c88990d33542c44584f8b086a340acf08c5ac231a4658d100000000412d8ab2c4870a038,
    0x4a9911305b46c68888b0c472b4446816ce95a0634435cca9831321aea54c88990d41542c44584fbb086a340acf882b16970a4658d100000000412d8ab2c48789038,
    0x2c6888990cfd63444443675b1a22344318ca9831321ab656888d10d4d2b444681693a5382109a700a1c1497224cd8d100000000412d8ab2c50587098,
    0x58d1113219fec6888886ced6344445862495a0634435e4a9911321a3e56888d02d29626444c85acb1a22340ad6806c16a32368d8d100000000412d8ab2c50589078,
    0x2c6888990d0163444443674b1a22221b0f4a9831321ace56888d10d6d2b4446886a7ac18a205a8e00ec16972245d8d100000000412d8ab2c50707038,
    0x58d111321a0654c18982d9b2b4446816cf95306260b48cad111a21ade56888d02d2b5181c2984fca5a8222c2725811713216985a1ca097224cd8d100000010032d8ab2c50707078,
    0x58d111321a0ac6888886cf16344445862695a0634435aca9831321a5e56888d02d354b4244584e3b1a22340ad70a2314971468d8d100000000412d8ab3244589078,
    0x1634444c8683b1a22221b3cd8d111a218cac68888b0c4f2a60c4c16bb9530626434dcad111a21aa256888d02d394a6244584e7a5382221a728a0a15b29485d8d100000000412d8ab324458a098,
    0x1634444c8684b1a22221b3bd8d1111618a2c6888886c4b2a60c4c86bf95306264350cad111a21af656888d10d535c214650525ac18a221a8f8b0a1432936658d100000000412d8ab324470a038,
    0x2c6888990d0b2a60c4c16d2b1a2222c314cad111a05b4254c18990d452a60c4c169e95a2234435f4ad111a05a76968485309cd5181c4c84fda5a823442745811713216a45a0bc1231ca558d100000010032d8ab324470a078,
    0x254c18990dab2a60c4c16d495a2234436acad111a05b5254c18990d832a60c4c16a395a22344360cad111a05a8ea30389909fd542c46884feb086a3442d0588331a216a0594ba0231a4658d100000010032d8ab324870a058,
    0xe98844c852d56162068a82155c0508d6f5d5088990a50a56420634ec88d6142c297d50b11845416a8c88c22a01632846885b2959422642d886410eab224cd8d100000000412db212c407070b8
  ]

set_option maxRecDepth 4096 in
private def certLRRLRRR : BTree :=
  .leaf [
    0xa1ac285852c70d4142c2822b0b10b4141cbaa06842b6cea8444c852988d6140ca97466a0a06541d9aa06842b71622c46885b1b1a22340ad8012c62975a4658d100000000412db212c50707038,
    0x254c88982b752a6442c25b77294142c2832b19113213fe54c88584b6919a82303506b1a223442dd58d1119416dec6888ca0b69538446814ffb1a223442d9836220351d4cd8d100000000412db2130446860b8,
    0x254c88990b792a6442c25b97294142c282ca9910b096f558c88990a02cab035015b7b1a223442ddd8d1119416e2c6888c84b6d634446505b5b1a22340ad888c0ceab0b4758d100000000412db21304468a038,
    0xe98844c152f2d581c212dd2b0b10b414214a588530a636344444363375422264295972a0e14140eb3108d02a60cab0380a5bc8e94222c284d70a118454c6a8c88ca0a052b2844c85b3b1a22340ad90b0940351366d8d100000000412db21324470a038,
    0x95a06260af6cad030b4172e56818584ba12a6444c85b4b1a223442f6d8d111941742c6888c84b976260c6815b4b1a223442e2005962ab5c88d8d100000000412dda12c406890b8,
    0x2a606c4455cec6888886d0cec2144c856452b2133027656621182957ea8587022aef634446885c594b0a2642f8812ba0a7224cd8d100000000412dda12c4c5870b8,
    0x95306260aee4a9830b0974654c185a0bc4ac6442d04ffb1a223212f158d111a21772c6888ca0ba35380c6424ffb1a223442e3012ba0a7224cd8d100000000412dda12c4c6860b8,
    0x4a983132177654c18584b98ec2144c855bacc423442add8d111a21776c6888c84b99632846885f3b1a22340adf0129a1a32245d8d100000000412dda12c4c687038,
    0x953062642ef2a606cc415d9d8428990ab8ac6442d0500acc423442ae58d111a2177aa85870a0aed5380c650500b1a223442e3d8ca11a217c05b0314a7224cd8d100000010032dda12c4c6870b8,
    0x12a60c4c85e0953061612ebca9830b417a654c18584bd0ac6442d0501b1a223212f1d8d111a2177ec6888ca0ba5634446425cdb1a22340adf8129a1a32245d8d100000000412dda12c4c68a038,
    0x54c0d9882bad8d11110da1dd8428990ac763444443634b1a223212f2550b0e0455e2c6888c84b9d296144c85f2b1a22340ae00136a1972246d8d100000000412dda12c4c787038,
    0x12b40c4c85ef95a061612f34ad030b4175656818584ba92a6444c85b5b1a223442f758d111909796c6888ca0ba7634446425cfb1a22340ae08a33a2170a46d8d100000000412dda12c50689038,
    0x2a606cc41616c68888b0d13634444436887610a260ab6d8d11110d8d4b95068c0a075988465056ab1a223212f3d50b0e04561ec6888c84bad296144c85f5b1a22340ae100a9a232936658d100000000412dda1324c60a038,
    0x953062642f0ca9830b4176153036a10b0cec2144c85677610a260ab32b191130540ab3108d10acf59884681566b1a223442f0d8d111941762a8587110b0d5380c681502b1a223442e1d8ca11a057d03ac11a231a46d8d100000010032dda1324c68a058,
    0x2a606e2055c9d8428ca0ac2ea844642528acc423212b0d50b0e2215cab8818ca0a51634446885cab1162340b1e8661802ae568d8d100000000412dda22e445880b8,
    0x953063212ed3b085194158254c18c84bd7634446425eaaa161c442ba58d111909766b8818ca0a532941c68863ab1a223212e405656016a346d8d100000000412dda22e44788038,
    0x2a606e14161254c18c14bb6ec21468156b953063052f63aa1119414aeb3108c22ad7634446425ecaa161c442c258d11190976eb8818d10a57622c4611641b1a223212e480a915b29485d8d100000000412dda2324860a038,
    0x222c6ca819e5d8426222da0e505210b61da5381c282f4550b0e20556d894a80b4a15517038506169530616831a8128a614a368d8d100000000412ddb0404060a078
  ]

private def certLRRLRR : BTree := .node 18 certLRRLRRL certLRRLRRR

private def certLRRLR : BTree := .node 36 certLRRLRL certLRRLRR

private def certLRRL : BTree := .node 71 certLRRLL certLRRLR

set_option maxRecDepth 4096 in
private def certLRRRLLL : BTree :=
  .leaf [
    0x60d89a2230d322c4d111891ca424e10c50e50527086232ac60b81282d50b0e20559ac4588d10c89634446885e7b13223442e78128a614a368d8d100000000412ddb0404c58a078,
    0xc1b1346062964589a3030fb94849c218a5ca0a4e10c3e5ca832a0506aa161c442b3d29c0e14178d9b025190a196328468860dacc423282b3d8d111a2178c5b00a614a368d8d100000010032ddb0404c60a078,
    0x183626a02c36c8b1350162072829384310394849c2186cb9506a10a13542c388156aa5a81c40ae9d88b11a21926b2a07102c935988468856ab13223442e9872b02226245d8d100000000412ddb0404c68a038,
    0x60caa340b67b22c5110d899ca424e10c4ea5059710678aa161c442b6b1294d11142ec4588d10ca3626446885d4b1a223442f20c2dc4171a50d8d100000000412ddb0404c786078,
    0x2c68888b0d1681b182a36755282d888b41d29c0e1417999b028194a1b517038506139530616831a011a06156274d8d100000000412ddb04050606078,
    0x529c0a1618d903632d40cfd634444c86365290d98833f17620cc414b694e070a0bcacd8144c850eb194234430858d111a217945500461b6368d8d100000010032ddb04050609078,
    0x1634444c86aa7610a0652add6620e2219499a2208c6bff5464381154e958462642e086208c94a5acd8d100000000412e0212c40687098,
    0x2c6888990d56ec2140ca55cacc41c44328b3444818d806a70170a0bed5c40c60a54e950662642e10629ac23224cd8d100000000412e0212c406870b8,
    0x2c6888990d592a60c4c15e8953222642ded8d111a218aac6888ca0c03634446425ffb1a223212fb0418689b5c88d8d100000000412e0212c4068a098,
    0x2c6888990d5b2a60c4c85ebb1a2232131a58d111a218aea8588c22a275c40c60a54f958462642df86208c9b624cd8d100000000412e0212c40787098,
    0x58d111321abac6888886d20ec2144c85612ab80b112ded6620e029926a8c87022aa7632846885c2b11623442e08629ac23224cd8d100000000412e0212c4c5870b8,
    0xb1a22264357d8d11110da3a56818982ba0e5282660506b1a22321306d8d11194180ac6888d10bf9538438815f7b1a223442fa012916231a4cd8d100000000412e0212c4c6860b8,
    0x2c6888990d616344444368cacc41c44321b34441989802a8c870a0aa92a0cc4c85bfb19423442df01abc2972245d8d100000000412e0212c4c687038,
    0xb1a22264358d8d11110da35d8428990abeac2c42d0505acc41c4432233444998180ea8c870a0aab5380b8505fab19423442e1d8ca11a216fc5741ac23224cd8d100000010032e0212c4c6870b8,
    0x58d111321acac6888886d1ee5282660505b1a2232130758d11194180ec6888c84c01634446885fdb1a22340af8012b16270a45d8d100000000412e0212c4c68a038,
    0x58d111321acec6888886d22ec2144c8560b1a22321307a344658899b2a8c870a0aaf2a0cc4c85c1b19423442e001abc2972245d8d100000000412e0212c4c787038,
    0x2c6888990d6963444443695953062642f517540c8896dac6888d10c595988380a64ab11623442df80eb089522acd8d100000000412e0212c50587098,
    0x58d111321ad6c6888886d292b40c4c15d42ea819502dbd8d111a218b6c6888c84c20cd113460605b1a223212fb8a3314972254d8d100000000412e0212c50686098
  ]

set_option maxRecDepth 4096 in
private def certLRRRLLR : BTree :=
  .leaf [
    0x2c6888990d6d63444443693acc41c4432856620e2219099a2260c4c095380b8505f9950662642e001abc2972245d8d100000000412e0212c50687038,
    0x58d111321adec6888886d252a60c4c15e42ea819502dc56620e22194eb3107110c8acd113460606a9c05c282fc58ca11a217045cc3149b224cd8d100000010032e0212c50687098,
    0xb1a2226435c58d11110da5a54c18990bc52b40c4c15cba8c61c40b0b58d111941816c6888ca0bf15380b8425f7b1a223442fa8951a0331d4cd8d100000000412e02130446860b8,
    0x58d111321ae6c6888886d2f2a60c4c85e9b1a22321308d8d11194181ac6888c84c09634446505f9b1a22340af8882eac270b4758d100000000412e021304468a038,
    0xb1a2226435d58d111161a66c6888886d312b40c4c85d5a8c61c44309d8d11190984ac6888c84c0f538438885fbb1a22340af9017312a75131d8d100000000412e0213050687038,
    0x1634444c86bbb1a22221b4eca98313057b2c6888ca0c6b63444642633b1a2234431756620e10997aa8588c22a2d5c40c650553b1162340ae3006915b49485d8d100000000412e021324458a098,
    0xb1a2226435e58d11110da6a54c18990bc72b40c4c15cfb1a22344317d8d11190984ec6888ca0c13634446505fab1a06340afb8112149b1d4cd8d100000000412e0213244686098,
    0x1634444c86bdb1a22221b4e3b0850b4159ab3107102cc7598838816578e84622c28ad8d111909822a7017110bfb5c40c65055495066260ae2806915b49485d8d100000000412e021324468a038,
    0x2c6888990d7d6344444369b7610a1682b3ca983130579dd85085a0a6359883888664acc41c40b2cd8d11194182aa8588ca0a2b5c40c650555a9c05c442fe58ca11a057103300c5271da558d100000010032e021324468a098,
    0x2c6888990d7f634444586a3b1a22221b4f3b08513055ad4a588d10a635988385065db1a2232130a570a11909526a8c870a0ab1622c46885c4b1942340ae2822d8434936658d100000000412e021324c60a038,
    0x1634444c86c0b1a2222c35058d11110da7e56818990ba763444650616b1a2232130ad8d11190982ec6888d10bfd634446505fbb1a22340af9862d8c14912e58d100000000412e021324c687038,
    0x58d111321b06c68888b0d45634444436a17610a260ab5394a11a05426b3107110cb159883881656b1a22328306550b11a2145ea8c87110ab35380b8815feb19423442e3d8ca11a057183300a6271a46d8d100000010032e021324c68a058,
    0x2c6888886d48ec2146505645616234428256620e1099322a194630a6f5464388854fb19423442e487618022e568d8d100000000412e0222e445880b8,
    0x2c6888886d4aec214650563b1a2232130bc54328c614d2b8508d10a6d54643888551b1942340ae404258c16a346d8d100000000412e0222e44788038,
    0x2c68888b0d4f634444436a656162344283d6620e14192ec6888c84c315c28468153b95066340ae406258814e266d8d100000000412e0222e50608038,
    0x1634444586a9b1a22221b543b0851a055b558588d10a115988381165fb1a2232130cc54331305516b8508d02a8d5c40c688557b19423212e5022405ba9585d8d100000000412e022324860a038,
    0x2c6888990d8f634444586c47290982a27bd2e20e1417518a6260a89e52a0cc2d0688a9c05c442fb816111232b68d8d100000000412e02640406080b8,
    0x58d111321b22c68888b0d8b634444436c3a5c41c282ebd2e20e1417318a6280a69e72a0cc2d0687a9c21c282fd8b1b1014a266d8d100000000412e0264050608038
  ]

private def certLRRRLL : BTree := .node 18 certLRRRLLL certLRRRLLR

set_option maxRecDepth 4096 in
private def certLRRRLRL : BTree :=
  .leaf [
    0xb1a22264364d8d111161b1ac6888886d84cd8146884fb66c4232826b52e20e141762971070a0b9acd1146884f5b19423442e7d8d111a217dc5c82061b6368d8d100000010032e0264050608098,
    0x12a60c4c867e953062643382941681714d9d85081a2a6d63444688630ae10a30529a0620749b224cd8d100000000412e02b2c40787098,
    0x254c18990cf5634444436ca2e888350affd8d1119098691a1c1132ce4cd1106a1600950662642d880a91332a2acd8d100000000412e02b2c4c587078,
    0x9530626433dd8d11110db2dd8428990a70a50ca6605372e889310b00d8d11190986eb8428ca0a84cd112621603b10663442d900a91332a2acd8d100000000412e02b2c4c5870b8,
    0x4a99113059fec6888886d98e508a66051395a22260affd8d03190987ec4c18d02ce76264468866cb1a22340b00056114332368d8d100000000412e02b2c4c58a078,
    0x4a9911305a0ac6888886d9d2b40c4c16015616216828a58d111909876c4c18d02ce36340c681604b13223443368a20ac971a54d8d100000000412e02b2c4c786078,
    0x254c18990d01634444436cd5282d42c29aa943299814d2c6888c84c391505a81953cb10663442d80828ae971a4658d100000000412e02b2c4c787038,
    0x4a9831321a0654c18982ce8ec2144c853756162168289d89831a059d62a0b50b0a7b1505a85853b4688cb5033658c231a216c450e3a09b224cd8d100000010032e02b2c4c787078,
    0x4a98313219f2c6888886d9f2a60c4c866f7614216829d97444d085812c6888d10c636344464261e66889a10b03022d503462acd8d100000000412e02b2c50587098,
    0x2568185a0c412b40c2c26215282d380a9f4ad03130581656888990c0563444650621b1a2232131058d031a0580a2a195190a7d63444688605b086a3442d9822852b45a8cd8d100000000412e02b30486060b8,
    0x95a06168311ca98313059e14a0b4e02a752b4444c8603b1a22328311589911a059da2a195182a7363444688606b086a340ad8899b142b0a6658d100000000412e02b304860a038,
    0x12a60c4c1683b1a22221b684a98313059c8aa1c6842ce6ec2842d054695a22260b0458d111a218cac6888c84c4b5c21465053aaa162308a8a822829b55485d8d100000000412e02b324458a098,
    0x12a6444c867db1a2222c369d8d11110db44ba147102c0b2b4444c8609b1a0632831258d11190989ac4c18d02cdd6340c681607b1a2234430580a40c969a94d8d100000000412e02b324c606078,
    0x254c18990d09634444586d4b1a22221b6929416e2055094a198d02a8ae508c688515b1a2232831458d11190989eb8428d02a87542c4611517b086a340ad908690835136658d100000000412e02b324c60a038,
    0x4a9831321a16c68888b0dab2a60c4c16777610a260a9f4ad11132182958588990a2d63444650629b1306340b3cd70851a215111a1c7102cdd6344468860cae142340aa4d8c231a056cc5061a12b236558d100000010032e02b324c60a078,
    0x306c49911b2983624c88da6e521270862245ca0a622dc55190e2055a2c4588d10b9763444688614b132234432380ad1a32a368d8d100000000412e030404c58a078,
    0x60caa260b0f322c51909b454a432e20cece505270861caa321c40ab6571111a055d6c4588d10bab6264468864db1a223443078128a5971a50d8d100000000412e030404c786078,
    0x117608d16f12ea1016a3222acc08b81b1d9a140998b972b08c2d0694b1a063443080a20b1b462acd8d100000000412e0304a40687098
  ]

set_option maxRecDepth 4096 in
private def certLRRRLRR : BTree :=
  .leaf [
    0x8bb1c08b78175080b51908ba8405a8c86ec2831116954217432a3430610a69aa44cd8d100000000412e0304a40787098,
    0x1634444586e32ea10a62332b9484842d83dd8506222d211d052303572958461683478620712a6568d8d100000000412e0304a40788098,
    0x2c68888b0dca0a72c4196e42ab10c68309ab0b08c61a3d58584630d194b88380a5cf9506614c34e0ae0b022624cd8d100000000412e0304a4c5870b8,
    0x58d111161b92c6888886dac556228c162f5616118c3472b0b08c61a3695187084bc72a0cc29869b9506614c34d082d81225b88d8d100000000412e0304a4c5880b8,
    0x2c68888b0dcd634444436d75616118c34a2b0b08c61a4a97107084bb52a0cc298696b13063443278aa0b032a368d8d100000000412e0304a4c58a078,
    0xb1a2222c373a06b85381b88aac431a0c2cac2c23186a25616118c34fb3428a32174e97107110ba72a0cc2986a29506614c34fd4606e141858516511a2624cd8d100000010032e0304a4c6870b8,
    0x1634444586e8b1a22221b6c294869c2192158584630d332a0cc298699b1306344324012865972a50d8d100000000412e0304a4c786078,
    0x1634444586e905394a0e373394849c2184958584630d2e842e88536879506614c3498170b4971a4658d100000000412e0304a4c787038,
    0x2c68888b0dd488b1c4586e872909384308ab0b08c61a623a0a4e10aeb5c4446885759506614c34c58d031a218444d2e01b32a4cd8d100000010032e0304a4c787078,
    0x1634444586ec0539540cb75975090b41941d8506620d692b2842d06c2a5c41c052e681a0b1ba624cd8d100000000412e0304a50587098,
    0x2c68888b0dd7634444436d92ea122643353b0a0cc41aba565085a0d874a8c38425e59584616834f882d81265b88d8d100000000412e0304a50588098,
    0x4aca10b41bc8851d4cc0dd65d4242d0651959421683633b0a0cc41ab59a148990bab4b8838885d29584616834d58d031a2184c4b80b1b462acd8d100000010032e0304a50687098,
    0x1d8116a02daca521a3186525290d18c328ab0b09c21a422a0b45c0ac34a8c38425e895066340b5d842d82325368d8d100000000412e0304e445880b8,
    0x1634444436da5290d18c327294868c619362a0b45c0abd1505a2e055d95066340b5a021561c68c46d8d100000000412e0304e44788038,
    0x1d8116a10dc9634444436e22ab12161315ab0b09c21a911a1c8584bd54a8c38505e695066340b568a2560971286d8d100000000412e0304e50608038,
    0x58d111321bcd035c0a16de25d4216a065655981380b62334285a8177205593106d112b08c6886b5b1a063443168aa0a416a3a8d8d100000000412e0314c44588098,
    0xb1a2226437a206b8d421bc0ba842d40cb05d4216a065776141c4434eb34285a817799a142d40bbb5c4446505859584634435658d031a218a85a806596ac88d8d100000010032e0314c44788098,
    0x1634444c86f6b1a2222c3794aca11a05bb0ba848d10cc72b2846886c976141c40b5db34291a21782971070a0bb15c44468158695846340b5e58d031a058bc4880a716a3a8d8d100000010032e0314c50608098
  ]

private def certLRRRLR : BTree := .node 18 certLRRRLRL certLRRRLRR

private def certLRRRL : BTree := .node 36 certLRRRLL certLRRRLR

set_option maxRecDepth 4096 in
private def certLRRRRLL : BTree :=
  .leaf [
    0x2c68888b0df34a70270868ba54614643459742811716b4ba840538b5b2b08c2985cf95a0622c2e784dc029b2c68d8d100000000412e03a4040608098,
    0xb1a2222c37d8711b0a61be0bb1088b09a963444688636b194226431b52a30a321a28ba1488b0b5c5d4242985ae9584614c2ea4ad0311617505430469b2368d8d100000010032e03a4050608098,
    0x16344464268c95306260ae658d111a21996c6888c84c855380b85054e9432a2642f908120c97254cd8d100000000412e2a12c40687098,
    0x2c6888c84d1aa981b111576aa161c08b07d8d11190990ea70170a0a9f5a84468854e9422e26431c08eb2023224cd8d100000000412e2a12c406870b8,
    0xb1a2232834b58d111909a3a54c18982ba32a6444c85b7b1a22328324d8d111909912a7087110aa56260c6815f89416a2642fa8399602b5c88d8d100000000412e2a12c406890b8,
    0x58d111941a5ec6888c84d1f2a60c4c15d7953222642dcd8d111a2199ac6888ca0c9563444642645b1306340afd015868955c88d8d100000000412e2a12c4068a098,
    0x58d111a21a92c6888c84d20a981b310572b1a22321343550b0e045856a8c87022bf563284688638b11623442f908eb2023224cd8d100000000412e2a12c407070b8,
    0x58d111a21a96c6888c84d232a60c4c85dab1a22321343d70a0e04593ea8587022c25546438115f8b11623442f9882d0c97224cd8d100000000412e2a12c40787098,
    0x1634446886a6953062642ecb86a08171412b3108c14a6f5c283850660b11623442f8082d0c97224cd8d100000000412e2a12c50587098,
    0x2c6888ca0d312b40c4c15e6953222642db462a28c0d44ec6888d10ccf6344465064ba9c21c40aa8082d0c97224cd8d100000000412e2a12c50686098,
    0x1634446426928856518c29b550b0e14185ec6888c84c8d5a8446885519422e26431b882876972245d8d100000000412e2a12c50687038,
    0x2c6888c84d272a60c4c15ce70d4118c283d66211a214d2c6888d10cd1542c3850618ad4223442a7ca19513217c459450c97224cd8d100000010032e2a12c50687098,
    0x58d111941a66c6888c84d292a6444c85b8b1a2232133658d111941932c6888c84c8f538438885569416a260af8812d62170a45d8d100000000412e2a12c50689038,
    0x2c6888d10d4f6344464269554c0d9882ba442b2a0654eec6888c84c91622c46885f1b1a22340b1b882876972245d8d100000000412e2a12c50707038,
    0x1634446886a8b1a2232834f4a983130576ec6888ca0d105ab034445baacc4232129f58d111a219a6a8587022c5b546438115fcb1162340afa042d05b29485d8d100000000412e2a1324458a098,
    0x58d111941a7e54c18990b9b2b40c4c15e5a8c62340a8a58d111a219aac6888ca0ca16260c6885f6a9c05c212a80130b8951d4cd8d100000000412e2a13244686098,
    0xb1a2232835058d111909a6a54c18990ba56344464266db1a22328328d8d111909936a7017110ab56260c6885f99416a260af908d2601b2346d8d100000000412e2a13244689038,
    0x1634446506a1b1a2232134daa606c44561911636214ce7542c385062bb1a2232832958d11190993ab5088d10aaf5a8446885549414e260b1c042d05b29485d8d100000000412e2a1324468a038
  ]

set_option maxRecDepth 4096 in
private def certLRRRRLR : BTree :=
  .leaf [
    0x2c6888ca0d456344464269c953062642ec4a9831305758b5606a10b795988468153ab1a22344335d8d11194194ea85870a0c595a844688555ad422340aa9ca19513057d4611865231da558d100000010032e2a1324468a098,
    0x2c6888d10d53634446506a3b1a2232134eaa606d421612c6888ca0d1288b1b84266eaa161c08b17d8d11190993ea8c870a0bfd622c46815f5b1a22340b1c042d8432936658d100000000412e2a1324470a038,
    0x2c6888ca0d5ca981b88157374c42321296d662119094e2a8587110c1d546438885f6b194234431f80e039a2e5a8d8d100000000412e2a22e445880b8,
    0x2c6888d10d71634446506af95306308aee4ad0318297b654c88d02b7510aca84353eb1a2234432ed8d11194195ac4c18c22bf95380b80a552b1a2234432080ad6116a131d8d100000000412e2a22e447060b8,
    0xb1a2232835858d111909aaa54c18ca0bba88b188ca672b1a2232832bd8d111909952a7017110aa92845c68163ab1a2232131c852c60169131d8d100000000412e2a22e44708038,
    0x2c6888ca0d63634446426ab953063282ef2a606e2215dd43585182a5f59884681542b1a2232832c550b0e221852a7017110aab5380b888553b194234432058ca11a058e8534550344b7158d100000010032e2a22e447080b8,
    0x2c6888d10d73634446506b2b1a223213564a983194178254c88d10b796344464266eb1a2234432f58d111941966c6888c84cab6260c6505feb1a2232131d042d8c16912e58d100000000412e2a22e4470a038,
    0x58d111941acec6888c84d5aa981b888575b1a22321337d50b0e221846b8507110c91546438885f9b1a2232131d87a6801aa346d8d100000000412e2a22e44788038,
    0x1634446426b450d61170296442b28b814d6c6888c84ce16344464265ab1a2232131e05a6801ae266d8d100000000412e2a22e50608038,
    0x1634446886bab1a2232135acad0319417be54c88d10b7710aca819539b1a22321338d8d111a2197ec6888c84cb75384385055ab1a2232131e80ad6146a131d8d100000000412e2a22e50707038,
    0x1634446506b7b1a2232135b2a606e2215e143585190a5d10aca8c853d8856546429e58d111941972a8587110c335380b881557b1a2232831f58ca11a058f453450a444b6a58d100000010032e2a22e50708058,
    0x1634446886bfb1a2232135daa606e141615d3108c22a5f10acb421542b1a22321339550b0e2218aac6888c84cc1546438885fdb1a2232131f842d05b29485d8d100000000412e2a2324860a038,
    0x2c6888d10d81634446426bc953063442efcad0319417ba21595032a7563444642673b1a22344331d8d111909986c4c18d10bfb5380b8505569414e30531d04258c16912ed8d100000000412e2a23248707038,
    0x1634446886c1b1a2232835f58d111909af654c18d10bc2a981b88858774c42305298566211941512b3108c14a8763444688664b1a22328331550b0e2218bab5088d10ab35a844642558b1a2232832058ca119099043544a432956658d100000010032e2a2324870a058,
    0xb1a223213654a983130590ab8427014c87634446886549422e2642f883611427224cd8d100000000412e2ab2c40707078,
    0x2c6888c84d96a981b31060e95306260b21ba620d421932b8427014c89542c3811614b086a3442e288eb1022624cd8d100000000412e2ab2c407070b8,
    0xb1a22321366ca983132196a54c18982c8d2b4444c8617ae109c0532281607497224cd8d100000000412e2ab2c40787098,
    0x2c6818ca0d99634446426ce95306260b25ca9911321942c6818d02cab6260c681612b132234430a8aa20c172568d8d100000000412e2ab2c40789078
  ]

private def certLRRRRL : BTree := .node 18 certLRRRRLL certLRRRRLR

set_option maxRecDepth 4096 in
private def certLRRRRRL : BTree :=
  .leaf [
    0x95a06264310ca983130597654c88990c892b4444c160db1306340b10d8d031a21976c4c88d10c1b63444681644b086a3442e20628aea25c88d8d100000000412e2ab2c485890b8,
    0x95a062643104a983130595953036604c2d2a6444c8649b1322340b1058d031a05926c6888d10cad542c3850616b086a3442e3012d12225a4cd8d100000000412e2ab2c487060b8,
    0x12b4444c161a9530626432bd89831a0586ac6888d10caf620cc6885f0b086a340adf0a25cc172246d8d100000000412e2ab2c48707038,
    0x95a22260b0dca983132196153036620c2ae9883508649b1306340b0dd7084e221926c6888d10cb1542c3850615b086a3442e3d88331a217cc59457022624cd8d100000010032e2ab2c487070b8,
    0x4ad03132188e56818982c3f2a60c4c866395322264326589911a05892c6888d10cb3542c3850613b086a340adf86282ea31a4658d100000000412e2ab2c4870a038,
    0x4ad03132188a56888982c3b2a60c4c865f95322264328d89911a0589ac6818d10cbd62644688616b086a340ae08c2eac170a4658d100000000412e2ab2c48789038,
    0x74c09888b244ad111321861d3106214c8563444642674aa161c08b0c01607497224cd8d100000000412e2ab2c50587098,
    0x2c6818ca0da72a6444c864595a22260b0858d0319099e2c6818d10cc36264468860eb1a22340b238c20d6a32368d8d100000000412e2ab2c50589078,
    0x1634446426cf54c0d988308ba620d42192ec6888c84ceb542c3811619b086a340ae00d6614172245d8d100000000412e2ab2c50707038,
    0x256888982c3ca981b31061274c41a84325589831a05872c4c18d02c1f6344468865cb1a22340b244a11713217c851656097224cd8d100000010032e2ab2c50707078,
    0x2c6888ca0da32a60c4c864a95a22260b09d8d0319099dac6818d10cb76260c688611b1a22340b268128ac971468d8d100000000412e2ab3244589078,
    0x58d111941b4a54c18982cc12a60c4c864e95a2226430cba620cc0995ec6888c84cef5c213850659aa161c08b16015035b29485d8d100000000412e2ab324458a098,
    0xb1a2232836a58d111909b4153036a10c552a60c4c865274c41a80b2fd8d1119099e6b84270a0cad542c381162eb086a340ae104282ab3136658d100000000412e2ab324470a038,
    0x1634446506d595a22260b12ca983132194d53036a10c5ae988350165eb1306340b13d7084e141962c4c18d02c2963444688662b1a22340b27ca11713217d4372d20231ca558d100000010032e2ab324470a078,
    0x256888990c532b4444c1628953062643322a606d4218bdd3106a02cbb6260c688629b1306340b1457084e205976c6888d10cc9542c388862fb086a3442e1d88331a217d057452c231a4658d100000010032e2ab324870a058,
    0x66850346323b3508195191e97107110a956308c650647b1a06344323882e41b3644cd8d100000000412e2ab4a40707078,
    0x19a140d18c8ccd420654646ae221c2131b882b4295644cd8d100000000412e2ab4a40787078,
    0x1aa308465a29031d41c2d155c44388863ca5c41c2129f80a6a416a2acd8d100000000412e2ab4a50587078
  ]

set_option maxRecDepth 4096 in
private def certLRRRRRR : BTree :=
  .leaf [
    0x19a148d10c9acd42465064d762221682c640d1b0a6163297107110a975c44388863bb1846328326d8d031a2193450e3071b624cd8d100000010032e2ab4a50707078,
    0x19a142d40cb6cd4216a066735461380b45a05ca1c45a2e97107084a816308c688667b1a0634432d81546817556658d100000000412e2ab4e44589078,
    0x334285a819719a142d40ca8cd4216a066866a10b50332bb0a11a21656068d2d40b295c443850638b184634433358d031a21954576400955b8558d100000010032e2ab4e44789078,
    0x66852340b30b35091a059aa56508d10c6cec2846815966223634431b40d1b1a0565a971070a0a835c44388163fb1846340b3558d031a05984472d00951ba558d100000010032e2ab4e50609078,
    0x254c18ca0cf52a60c65066574c41c2132958d1119099eab84270a0ca563444642665b184634431e8b140c169570d8d100000000412e2ac2e44588098,
    0x254c18ca0cf6a981b88160f74c41c21328d8d1119099eeb84270a0ca3542c388860fb086a340ae5082852b46368d8d100000000412e2ac2e445880b8,
    0x95306340b414a99118459fe54c18c22cd52a64468166795a2232131558d0318299f6c4c18c22c5f6264468162db1a2232133301507496948cd8d100000000412e2ac2e4458a098,
    0x11a232a30ddae981388864e74c41c28327142c65381bb6b84270a0c9d5c28388864eb184634431f58c231a218e45ae44014eb88d8d100000010032e2ac2e44608098,
    0x12a60c6506809530632133f2a606e22185ec6888c84cf95c2138506509414e3212e40ae50814e346d8d100000000412e2ac2e44788038,
    0x95306328340cad1119098c254c18ca0cd0e981388166095a22321315d898319098c6b84270a0ca76260c64262cae141c44327d8c231a218e85ae44014eb88d8d100000010032e2ac2e44788098,
    0x39414e22165dca0a7102b2ee981388866274c09c40b313a620e2219add3107102cd718a8b8885978c545c40acbd7084e2219aeb8427102cd75c283888662ae141c40b3158c231a21902c6118d02c802c8c50894e354d8d100000401032e2ac2e50788098,
    0x953063443424a9831829a0d530370a0c56e9883811663b1a2232834258d111909a0eb8427102cc7542c388862bb086a3052e4815035b29485d8d100000000412e2ac324860a038,
    0x4a9831a21a1656888c84c652a60c68866b95306305334ba620e14199256888c84c5d63444650685b130630531957084e221992c4c18c14c5d6344465066bb1a22321334d8c231a05904515d4094dc88d8d100000010032e2ac324860a098,
    0xb1a22344376d8d111909a29a32821c4b615c443881670b1a22340b38042942435a70d8d100000000412e2b04450606078,
    0x7604598836b58d111909b58855c4e02cf20baa17026260cd88c6831055016e10988295187110a2d63284688679b10663283130360b0346368d8d100000000412e2b04a407080b8,
    0xb1a2234437757102e141b5ec6888c84dae43aa46426212c589c28310d5086e10988697107102a93622c4650621acc0a3442a480a1b032a368d8d100000000412e2b04a4070a078,
    0x58d111941b69ca0a2e04dae42ae350167705c54a81b68866c50b41892b8427102cef150598836d1b1066328312022d61266468d8d100000000412e2b04a40788098,
    0x2c6888d10ddf5c40b8506d8b1a2232136c10e2a620db4cb12a8530da7152198836d39516214c36980ad6416a468d8d100000000412e2b04a40789078
  ]

private def certLRRRRR : BTree := .node 18 certLRRRRRL certLRRRRRR

private def certLRRRR : BTree := .node 36 certLRRRRL certLRRRRR

private def certLRRR : BTree := .node 72 certLRRRL certLRRRR

private def certLRR : BTree := .node 143 certLRRL certLRRR

private def certLR : BTree := .node 287 certLRL certLRR

private def certL : BTree := .node 574 certLL certLR

set_option maxRecDepth 4096 in
private def certRLLLLLL : BTree :=
  .leaf [
    0x23a4231a0dba0b8a85196d42c58816a30ec54166261b5183620998c03622c465061db13063443008358ac445c88d8d100000000412e2b04a44588098,
    0x2565085a0db60b8aa1196d00cd8886a31155016e14188aa8c87110bfec1b120cc5ff9506614c3680218ad2a5c88d8d100000000412e2b04a445880b8,
    0x2565085a0dcaec08b3106df2c58982a311d5086e14188ea8c87110c00c1b1308c600b1306344304009ea41a9c88d8d100000000412e2b04a4458a078,
    0x4aca10b41b92c6888ca0db60b8ac4196cb0cd8990a30d162c4c85187ea80b70a0c50c1b1340c603a8c0e30528a809ea41a9c88d8d100000000412e2b04a4458a098,
    0x1634446506dc8e908c6836b02ea85c418a487542e20c4819b118d0621aa02dc28310d5190e22182aa8c87110c13620cc650629b1162328312589831a21808516111236368d8d100000010032e2b04a447080b8,
    0x7604598837158d111941b7422ec2c28dc40baa461161b0cd89c08b0dd5016e14186e95187022a2f620cc65061ba8c0e308a8b882d42b30b4658d100000000412e2b04a4470a038,
    0x12b2842d06e7b1a2232836f3b022cc41b6887548ca0c4058b13850620aa10dc2831055190e221832a8c87110c17622c4650620b1306344306589831a2182c516607156368d8d100000010032e2b04a4470a078,
    0x12b2842d06e99594216837010e2a4271b3a2a433130d9d546438886046455184630200eb44156350d8d100000000412e2b04a44786078,
    0x23a4231a0dcd634446506df05c54a0e36502e2a5071b30332a8832d9f5405b85062564551a0630300eb44156350d8d100000000412e2b04a44786098,
    0x8e908c6836f474846341b5c17152a30daa0b8a95186d32c58a168313454166261b562a0b3130da754643888605b1162328313322a8d421814516607156368d8d100000010032e2b04a44788098,
    0x2565085a0dd1634446506e0284ae109b7402ea8e04587833628c22c3d5405b85061eb106632830f082d42b50b4658d100000000412e2b04a44789038,
    0x4aca10b41baac6888ca0dc32b2842d06d821c54c4c368962550a61b462a433130da3546438886079516214c368d89831a2181c516111236368d8d100000010032e2b04a44789078,
    0x95942168376046c64271a02b80a7110d015c44388867040d8c84e3380ba0c417624cd8d100000000412e2b04a50587078,
    0x12b2842d06eb05c55a10b66cad110b41a2823632838cfd032ac650596a5c41c0529a8220b1ba624cd8d100000000412e2b04a50587098,
    0x2c6888ca0dc40b8ab5016d22c58816a30d046c613319d6b8427110d0902ac94c4537b106632830f8760a4151b88d8d100000000412e2b04a50588098,
    0x1634446886f0ae205c28374162540a71b2823630d18ce94b88384253b9516214c3660621a1231b88d8d100000000412e2b04a50589078,
    0x4aca10b41b64155c29c0cf06a7022e063608d8ca8c33e310ab19418dab80a7110cf94b883888538b184634433c54607194145052a201ba62acd8d100000010032e2b04a50687098
  ]

set_option maxRecDepth 4096 in
private def certRLLLLLR : BTree :=
  .leaf [
    0x2c6888d10de35c40b8506e621570b4233c162542265b2e97107084a8d622c465062244570b423360a20a6971a4cd8d100000000412e2b04a50706078,
    0x1d8116620dd60a72a21c6eb05d51310b0e2a630ca81632068d8434b194b883850547b106632830e0818ac9b1a4658d100000000412e2b04a50707038,
    0x58d111a21bc9d8116620dc642ae16a067608d8cc4c33dd7014e2219ee971070a0a915c44388866fb194234433b58d031a219b4412915b32a4cd8d100000010032e2b04a50707078,
    0x3b022cc41b92c6888c84db20baa27016272c588468b0dd7084e2059ee05595182a8b620cc65061db194234433a8818ac9b1a4658d100000000412e2b04a50708038,
    0x2c6888ca0dc91d4098d068b21c5508cb67846c68b119daa80b70a0c474a8c3842513b19423443418a21a2b31368d8d100000000412e2b04e445880b8,
    0x58d111a21bcdca0a2e20dd2438a88996d42858c346341454866261b5103630d18ce363284688682b1a0634433880556846556658d100000000412e2b04e44589078,
    0x76045a84378d8d111941b95ca812e20d16438aa8196d02858d32233d046c698319fea84370a0c514b883842539b1066340b190a10c8975485d8d100000000412e2b04e445890b8,
    0x2c6888ca0dcf2b2844c16ee21d50c6831482ab8a3219e4a1634e10d0a11b1a70867daa10dc28314d7014e2219e697107110a7d63284688685b184634433ec4296a3214f8466a02c45b8558d100000010032e2b04e446890b8,
    0x1ca0a2e20dcd634446426e32ac0ca702ca10ea8c44587a2a0b3130d9d5c213888674b1942340b3e082d42b50b4658d100000000412e2b04e44788038,
    0x76045a8437858d111941ba422ec6818de08d8196a059421d51c08b12866c519098c6a84370a0c4b03469622594b1066340b188a5068465466d8d100000000412e2b04e44789038,
    0x1634446886f4b1a223283754aca11305bbc87153130daa0aae38886772858e340b3ec54866261b56b80a7110cee81b1c68866eb1942340b3ed8d031a219b8576200951b8558d100000010032e2b04e44789078,
    0xb1a2234437a90e2ac231b34b12a0d42d9b4b883811536acc0a30529b0560a417128cd8d100000000412e2b04e50606078,
    0x1634446426eb2ac0e2642ca962c41385872b8427102d0102ac94e0534b1942340b3f0423a0971285d8d100000000412e2b04e50608038,
    0x4aca11321bd6c6888c84dd88d81c68859595942264376962c458898c2068d8c84b2d4b88385053cb1066340b180423a0971285d8d100000000412e2b04e50609038,
    0xb1a2234437b4aca11305bc087157110da411b196a068108d8cb5033d57014e205a12971070a0a7b5c443881672b1942340b3fd8d031a059cc576200951b8558d100000010032e2b04e50609078,
    0x12b2844c86f295942260b7890ea8a32189cd5185190b2e58b117106316223632831b57014e205a0e05594e10a8563284688681b1846340b4144296a3214e8556300975285d8d100000010032e2b04e50689058,
    0x3b022d421bd822ec68c0decec08b5016f346c0e3442cb90ea8e1418c953187110b2e58b1465063281a363282cbd5086e2218ca97107110a871854b850597b1162344319566051a2150c55407497126658d100000010032e2b04e50789058,
    0xb1a2234437bbb022d421bd1d8116a02de80aae388868505571c40b42846c71a21a1423638d02d0b5c053888685ae029c40b42d2e20e22151297107102a896308c688685b1846340b42d66051a21512b3028d02a8825a846416ac68d8d100000401032e2b04e50789078
  ]

private def certRLLLLL : BTree := .node 17 certRLLLLLL certRLLLLLR

set_option maxRecDepth 4096 in
private def certRLLLLRL : BTree :=
  .leaf [
    0x14a432c28af488b184e1682a9981384362550b0a305a4d9b021116ab96328468869a95a0622c2f2814546952368d8d100000000412e2ba4040608098,
    0x158436444af281b1a0e167faa161460b48d50b0a305a32a8c87102c68cd81088b55bb194234434d8141b1232368d8d100000000412e2ba40406080b8,
    0x39484a02d5f103634cc0ced542c28c1690aa161460b46b3604604d5ba3a815086bc96328468869cb194234434b8141b1232368d8d100000000412e2ba40406090b8,
    0x39414a02d5ed116368c0cf1632846886c7aa161460b4ad50b0a305a499b025016abf632846886969530622c2eb014546952368d8d100000000412e2ba404060a098,
    0x3b01510655e5ca0a5016af488b1c4c867dae141c40b4ed50b0a305a623a815086bc5622c44c869f95a0622c2f18ad844152c68d8d100000000412e2ba4040788098,
    0x3b08511615f4a7602d08b68c1b11684621aa161460b57c5582a30576ec6508d10d3d622c44c86949530622c2e8019115b2ac88d8d100000000412e2ba40485890b8,
    0x3b08511615f8b95068889fec8b13284620ae141c44354550b0a305ad6c4588990d1d634446886889530622c2ea095084169c68d8d100000000412e2ba404858a098,
    0x1912a09c2d9d533027086c5aa16146435b33604232957ac6508d10d412a60c4585cd9530622c2e604d8441b2274d8d100000000412e2ba4048606098,
    0x1832a41c2d99542c28c86b3aa16146435847502a3217ad9b021194abb632846886a154c0d8312bb08d902236274d8d100000000412e2ba40486060b8,
    0x294165c415e991620d42c3b542c28c86aba9981384361b360463415bec6508d10d3f6328468868c9530622c2e904dd009b2266d8d100000000412e2ba4048609038,
    0x729094642bd94ec05a816d583622d40c45542c28c86b1aa1614643573360463415c23a815190bd5632846886a2b1942344347ca98311617445601d5235c88d8d100000010032e2ba40486090b8,
    0x2b016ca815e591626142c3f542c28c86adaa16146435554cc09c21b099b025190ac16328468868d54c0d850ac30ad830232266d8d100000000412e2ba404860a038,
    0x728294642be172a0d18140591626540c47533027086c6aa16146435bd50b0a321ad19b025190ac36328468868e9530622c2ec4a983116175c5610a59a9c88d8d100000010032e2ba404860a098,
    0x2b086ca815ed832a5182da7542c28c86c08ab05460aed58ca11a21a8ec4588990d332a60c4585cbb1a223443430ae101a32a50d8d100000000412e2ba40487060b8,
    0x5610d9502be39484a3215e591627102c49542c28c16bcae141c40b52d88b11321a5ac6508d10d21634446886899530622c2ea8b0890265a46d8d100000000412e2ba404870a038,
    0x294165c415f1912a8982da35c2838886a9aa16146435d236065c095cac4588990d412a60c4585cfb1a22344343816506971a50d8d100000000412e2ba4048786098,
    0x5282cb882bdb9484a3215e991628d02c4d542c28c16b8ae141c40b52236069c21612c4588990d35632846886919530622c2e98143b0972245d8d100000000412e2ba4048789038,
    0x14a438ca0b0254ac14c452840d8ca6233d206c653119eeb8507110d77622c44c868f95a0622c2f4014546952368d8d100000000412e2ba4050588098
  ]

set_option maxRecDepth 4096 in
private def certRLLLLRR : BTree :=
  .leaf [
    0x1912a09c2d9a81b18463674b1942344364550b0a321a9d9b027014ac5632846886999530622c2e708d8a41aa274d8d100000000412e2ba4050606098,
    0x388d8132df0c8b110e263040d8c87133f550b0a321a96c6508d02d84cd813888563b194234434908da009aa266d8d100000000412e2ba4050608038,
    0x2948719415fca95829c0a5281b194e068140d8ca7034058ca11a21b26a8585190d4ccd813888564b194234434a4ad031161798582846156368d8d100000010032e2ba4050608098,
    0x2941718455fd91620d42c3881b18662675aa16146435258ca11a05b0d9b0270a0ae363284688698b194234434988da009aa266d8d100000000412e2ba4050609038,
    0x3b01511615fec6888c84df0c8b118c263140d8cc6133e570a0e205ab6c4588990d2f6328468869595a0622c2f481452eb32245d8d100000000412e2ba4050708038,
    0xe521285858360ca9460b69222c6a10d9dea8585190d47542c28c86a18ea0542c2f3b36046069596c6508d10d7b632846886b954c0dc052bb816b88169131d8d100000000412e2ba44447060b8,
    0xa521a660588b1a2232137cb06c463098c911631194d07542c28c869ca9981380b63b3604626159ac6508d10d79632846816aa95a063442f7016b88169131d8d100000000412e2ba4444708038,
    0x1584370a0b04ec05465058831561464295a22c6a321a1511635190d09542c28c86a2aa16146434f33604626159ea8c87110c6b632846886beb1942340b564ad031a217b4522a80b54b7158d100000010032e2ba44447080b8,
    0x1ca0a50b0b00ec21461158860d89c40b13a22c6e1099e6a8585190d3b542c28c869bb1942340b6233604a1615aac6508d10d71632846816ab54c0dc08ac389606816912e58d100000000412e2ba444470a038,
    0xbb1011a29d8c19520e16cb60ca9070b65550b0a321aca2ac15182bb3632846886bf54c0dc052b98161b4231a70d8d100000000412e2ba44486060b8,
    0x39484a305604b95068c0a00c1b130a161b60d89850b0d550b0a321ab2b8507102d4d632846816ae54c0dc282c281b530231a66d8d100000000412e2ba444860a038,
    0xa505a70158860d8844cb12b06542329b42a8585182d7b533027016c866c08c682b458ca11a05b02c6508d02d612a60c6885df953063442ee812b88169135d8d100000000412e2ba4448707038,
    0x1ca425182b00ac64468850360ca946436ab0654a321b52a8585190d83542c28c16bf66c08c682b4c7502a3057b2c6508d10d83632846816b2953063442ef4a9831a21770322a80b54c7558d100000010032e2ba44487070b8,
    0x39484a32160958437110b065ca8388850260d89c44314b06c4e2218a2a8585190d7d533027086c9aa16146435db3604a3215aec6508d10d63632846816af953063442f0ca9831a057803a0447344c6ad8d100000010032e2ba444870a058,
    0x39484a3055fd83628132c3cc19540ca6cfaa161460b5cd70a0e205a9d1b032e20ae9632846816b354c0dc282ba814589b2942f58d100000000412e2ba4448787038,
    0x2c6888c84df462ac22e0527b1942344376d4630d421632c6888d02d155c2838816b4b1942340b5a014232c29a6658d100000000412e2ba4450608038,
    0xec214642589a54613842cad2a309c21652c6888d02d17542c28c16a9b1942340b62b3604e1415b2c6508d02d75632846816b654c0dc08abc0143aa469131d8d100000000412e2ba4450707038,
    0x2c6888ca0df6a521c6885893156146429552a309c2165e94e04e10c6d4a8c2708596b1942344363550b0a321aa19b027110adb632846886b7b1942340b5acad031a057bc522850c54b6a58d100000010032e2ba4450708058
  ]

private def certRLLLLR : BTree := .node 18 certRLLLLRL certRLLLLRR

private def certRLLLL : BTree := .node 35 certRLLLLL certRLLLLR

set_option maxRecDepth 4096 in
private def certRLLLRLL : BTree :=
  .leaf [
    0xba844c88ba06b5034605d0b1a2234437747414a10d836a8c85182d3d2b08c45860db130626434f0ad8a4152468d8d100000000412e2bf4a4070a078,
    0x72909405ab9bb0a110655cec6888d10ddf1d05284360e9584622c307055064172468d8d100000000412e2bf4a40789078,
    0xec28445857635a818312e658d111a21bc2b8817102dc7546428c16a69584622c30a814195232b68d8d100000000412e2bf4a50589078,
    0xba848c84ba86b5034605d1b1a22344378d8d111a05b66a8c85182d512b08c458616b1306264348814586171a4cd8d100000000412e2bf4a50706078,
    0xba848c84bae6b5038505d7b1a2234437ad7102e221baec6888d02dd7546428c86a5b1306260b52816981b2928cd8d100000000412e2bf4e50606078,
    0x40d8cc682c4322c45c415fd1a238d10af6cd813888583708a9070abcaa0c6c2315e5c14a4e02af6e52138425885282e3212bf8a0da8231c68d8d100000000412e2bf727ca09078,
    0x6b8846884ea4458d1702c1222c68b81605982a68c0afacca1151858266508a8c2c0a84571161609422b88b0b02e981468857d5610dc442c12b086e22160450650d3a628cd8d100000010032e2bf72889070b8,
    0x60d89888abd222c703295e99a2211a2af48531870a57a62529a842c03a0c518455e952237014af4e8854688580728294642c00b0161231b4658d100000000412e2bf728890a038,
    0xa8b8117037cd46308c61be022e52a06df08d11c68857c66c09c40abe2a446e2215f1d3028d02af8e52138885897610a3442c48a0a70429b50d8d100000000412e2bf7288a06078,
    0x6b8846884eba8b8117037dd46308c61beea3184630df4cd11385057e66c09c442bf3a44519415f9d3028d10afd5c4438886fbb1a2234437dd8d111a21be8410a0eb2a54cd8d100000010032e2bf7288a07078,
    0x58d10d181dc6c6886888ee163443888720b1a21a8438f58d10d111c1ac6888d10e01634434446fd5a9d09b2a50689049,
    0xae02933038fd70149831c76c6886a10e3f6344344471dae029c2837f58d10d111bfec6888d10dfd634434446fc5a9d09b324c686049,
    0x2c68868c0ee963443444773b1a21c4439258d10d421c8ac6886888e0f63443444702b1a0626438058d11110dbf42a410dd6a446c6880000000206e9d09b3240689059,
    0x2c68868c0eeb63443444772b1a21a84391d8d10d111c86c6887110e1163443444701b1306141b7fd8d111a21bf82a4112e8d266c6880000000206e9d09b324c686059,
    0x2c68868c0eef63443444776b1a21a8439358d10d111c9654c85190e492a6418c2721b086a16138358d111909bf4222890d8d266c6880000000206eb109b324c686059,
    0xa9c21a0638558d10e221cb6a7086a10e5363443460729b1a21a2238558d10d111c10221872c6ae46c6880000000206eb13203240608099,
    0x163443444778b1a21c4439758d10d181caac6886888e4ee508c2d0711b1a21a22381d0e15084dc180a610d6aa3c6c6880000000206eb13203248606099,
    0x2a7086818e135384350872bb1a21a30395d8d10d111ca2c6886888e1363443888705a9c2232837ed8d111a21bf41a204aa85b36c6880000000206eb1320324c608039
  ]

set_option maxRecDepth 4096 in
private def certRLLLRLR : BTree :=
  .leaf [
    0x16344350877bb1a21a303bd58d10d111de6c6887110e592a644642726b1a21a30385ca9911941c8a54c88c84e475a3046816feb1a2222c37f58d031909c0050630d1a63cac6880000000206eb511c3244706079,
    0x8c7442987cf8cd40a8c3b4466a05461d95aa608c14f552a64171076495320388bb050e151941c181a202dcaa346c6880000000206ec55a03240609079,
    0x8b9434607ceb1a21a30397b46c04389ea53a608d10fa32a64171076795320388bafd4e110345bf423040d9aa346c6880000000206ec55a03248606099,
    0x85aa22643b142d511305d8694e06a02e1ad1b033027acb1a21c44386b94a0e141eb254c88d10ec32a644681762a234622c38054e030a0dc0044450da264aac6880000000206ec56a13244686099,
    0xa8c6195038632a50cc09eae33508982ecd19a844c176372941c283d5d8d10d111c3254c88d10ecd2a644688763a634232837f568c10b09bf81428adaa642ac6880000000206ec56a13244689039,
    0xb1a21a303bfd8d10d111dfac6886a10e63610d428372595321460b90d84351321c8022240cda9c46c68800000002078b109b2a4c68a059,
    0x163443460780b1a21a223bed8d10d421ccac6886888e1d2a6428c8723b016a26438fd8d111909bfc11a40dda9c46c68800000002078b109b304068a059,
    0x163443460781b1a21a223be4a0a69c21cc6c6886888e612a6428c8722b016a260b8ed8d031a05bf42218b0c8d2a6c68800000002078b109b3050686059,
    0xcd812303709b1a21c4439bd8d10d181ccec6886a10e1ed5221113778b1a22221b81d0e151161c0011762dab6446c68800000002078b13202a4860a099,
    0x58d10d421e12c68868c0f0763443444782b1a21c4439a58435110dcc6c21a88b0e4d2a644650724b086a32138f58d11110dc0014208d3949aac68800000002078b511c2c50706079,
    0xa9c21950388d4e10ca11c42a7087110e6d63443508736b1a21a2239ad8d10d181c46c6886888e2163444458705a9c22260b8058d111a05c00112bad59096ac68800000002078b53a12c50689039,
    0x58d10d111e22c68868c0e732b4098d076eb1a21a2238a4a9905c41d7c22286e96a446c68800000002078c55a02a4860a099,
    0x58d10d111e26c6886a10e7b6344346073ab1a21a2238aca9905c41d803a6008cb1b46c68800000002078c55a02a50609079,
    0xb1a21a223c3b8294cc41eca568131a0edb6344344471395320b883b1511a30b09c1823600d9ab446c68800000002078c55a02e4060a099,
    0xb1a21a223c34a9825c41daec6886888e716344388871a95320b883b0d4e030329bf42218919953a6c68800000002078c55a02e50606099,
    0xb1a21a223c2ca9825c41db254c10e22ed36344344471295320b883b1d80b50a61c74115891a85336c68800000002078c55a02e50609039,
    0x2c68868c0f176344344478ab1a21a8439e58d10d111ceec6887110e3763443460716953223443b3d4e110b09c001428ada9096ac68800000002078c56a12c50686099,
    0x2c68868c0f190354c298849acc4216838e442b2c445dbec6887110e38ec2128c87b156321c443e854e030a61bfac4198d10e3e295050da9096ac68800000080178c56a12c50687099
  ]

private def certRLLLRL : BTree := .node 18 certRLLLRLL certRLLLRLR

set_option maxRecDepth 4096 in
private def certRLLLRRL : BTree :=
  .leaf [
    0x2c68868c0f216344344478db1a21c443a058d10d421cfac68868c0e336344344471795321c443b250e151305c001aa00d3a5c2ac68800000002078c96212c4068a099,
    0x58d10d181e3ec6886888f1d6344350873f8c545460bb658d10d181c6256818d02ed52a643888766a5c0a34437f580b51305c7c1b100d385a36c68800000002078c9621304468a039,
    0xb1a21a303c8972a05889eb5d3100e22dfaec213111706ac446305388570231829c3c116071d75286c68800000002078d909b2a50706059,
    0x6a521a303809ae208c61c2e54c82234e06e52818d070b4ec20465381c66a0d181c2da9486444e074c68468870bb1a22321381d8d111a21c04115889e85336c68800000002078d9320304860a039,
    0x6ac21c283814a9908c61c16354845c0e0b2a64111a70472a21c4438146a908b81c0ac6888d10e0ae5443888705b1a2232138258d111a21c08109891a85336c68800000002078d93203050608039,
    0x2ac61a22397b8a901c29e45d3100a32eec6c68111a725acc42340b86588b11a21c842a4811ccd2a6c68800000002078d95a02a50706079,
    0xb1a21a303ca58d10d111e4ec6887110e8b63443508742b1a22221b83d8d030a0dc18216105da9c46c688000000020829d09b2a50689059,
    0xb1a21a303cad8d10d111e4a50534e10e8563443444741b1306141b90d89830a0dc740b1966c8d2a6c688000000020829d09b324c686059,
    0x58d10d421e6ac68868c0f3163443444797b1a21c443a1ca4351909d0ac4c18886e4763444458708b1306221b8fd70150a61bf81a140d34c9b2c68800000002082a111c2c50706079,
    0x2c6886a10f3763443460799b1a21a223cb58d10e221d11d2147110f42ec05385071076046328387d66211a21dc6b84285a0e00299420a3ac98ac68800000080182a111c2c50707079,
    0x58d10d181e76c6886888f39290d270870894868b81383d8d11110dc3ac6888d10e175a3046886ffae02a32837f58d031a05c18032eacc8d2c6c68800000002082b109b3050686059,
    0xb1a21a223cfd8d10d421d3ac68868c0e9163444688710b1a22221b84d4e111941dc42230b0ca9b46c68800000002082b13202a4c6080b9,
    0x58d10d111e82c6887110ea36344350874fb1a21a303a4d8d11110dc282a20874a9b46c68800000002082b13202a50608099,
    0xb1a21a223cf58d10e221d4ac68868c0e95634434447466a911888bbc50e15084ddc03a11056aa3c6c68800000002082b13203248606099,
    0x15384440b79fb1a21a843a858d10d181d2ec6886888e8f63444688711a9c223283b858d111a21c181a188aa85336c68800000002082b1320324c608039,
    0x2c68868c0f45634434447a1b1a21c443a9d8d10d421d36c6886888e996344444370f72845950388d0e150a0ddc4142b0ea9094ec68800000002082b14212c50686099,
    0xb1a21a223d358d10d421d6ac68868c0ead634446887176a9813063d550e151941dc43aa004cb1b46c68800000002082c55a02a50609079,
    0x66888a81bd8546310a61e3e568131a0ed563444443712b1a22264386531a11305c742d600cd6ac46c68800000002082c55a02e406090b9
  ]

set_option maxRecDepth 4096 in
private def certRLLLRRR : BTree :=
  .leaf [
    0x14a704053738b1a21a303abd8d10d111d52c6888886e26e52828c87aca234626439054e030329dc05298119913a6c68800000002082c55a02e50606099,
    0x1634434447a3a8c6214c3c754631014de16c6888d10e30e52828c87aba634226438fd68c10345bfc1098b1a85336c68800000002082c55a02e50609039,
    0xb1a21a223d2d8d10d421d6ec68868c0eb163444688719b1a22221b8ad0e151941dc020e864c6a546c68800000002082c55a03240609079,
    0xb1a21a223d258d10d181d66c6886888eab634444c8716b1a22221b8a54e110345dc0221c119aa346c68800000002082c55a03248606099,
    0x2c68868c0f51634434447a7b1a21a843aed8d10d111d72c6888d10e372b40c68176e4e981a303e8d4e111a05dc452130d191aa6c68800000002082c96212c4c6860b9,
    0x33444a161eca06a95182ed76344350875ea5382141babd8d111161c6a56818d02edb6344468870da234632838f54e031909dc402b60d18ed46c68800000002082c962130446860b9,
    0x1634434447aab1a21a843b3d8d10d181d85ca881116e0553844650774b1a0632838858d111909c242148b1caa346c68800000002082d932030406080b9,
    0x1634434447a9b1a21a303b158d10d111d7d3b085190e076260c650737a5c0a3053ce43530a321c982c08b1eaa346c68800000002082d932030486060b9,
    0x2a7088816f5563443508768b1a21a303b1d8d10d111d82a7088ca0ee76340c650711b1a2232138558d111a21c1c1a1d11a85336c68800000002082d93203050608039,
    0x1634434607acb1a21a223d5d8d10d421d9ac68868c0ecb6344344476472941c44385d2e051941e76c4c18c84e674c68468872c72845c40b88d8d111a05c2011284d28c9bac68800000002082d94213050687039,
    0x2ea80c4c3bbd8d10d111eb4d6a05190e1b2a6428c172f56320c683924ad02a305c3ec6888d10e1b6344464270c86a6142c39358d031a05c40440365a264aac68800000002082d962130446860b9,
    0x22e50620df5943587084ebeec21211979caa322340b954aca08c61c842118a5cad286c68800000002082d98202a50706079,
    0xcab032227d29532118c386346c0c889f3cd8c24630f38e52827087acb1306344399d4e111845dcc2188d2d89b46c68800000002082d98203050606079,
    0x2c6886888f5d19a842987ab4cd819503d51b1848c61e75ca504e10f56d53028c87aaa5c0a3443ceca4345381c381182d1d85336c68800000002082d98203050608039,
    0x22e506261f52c6886888f5e6c6831117768e94088d3afd51911a21c9c2603c6d91266c68800000002082d98232c40707079,
    0x117285032fb25d5032227d450d61c283b2aae030b41cdd4ac880b4f231d28421a767aa322308b974aca11321c90420e0d2af586c68800000002082d99212c407070b9,
    0x2ea81c283eab2ac0cc09f5654c88982e1ad1b033027d1563222643ba4ad031305cdec6888d10e1a9d3038507d1b130634439bd4e111a05dd010b02f28ed46c68800000002082d992130446860b9,
    0x66889a223d358d10d421db6c68868c0ed4e528308c707b1a2234438bd8d111a21c3c2108a6ca9b46c68800000002082ed5a02a50609079
  ]

private def certRLLLRR : BTree := .node 18 certRLLLRRL certRLLLRRR

private def certRLLLR : BTree := .node 36 certRLLLRL certRLLLRR

private def certRLLL : BTree := .node 71 certRLLLL certRLLLR

set_option maxRecDepth 4096 in
private def certRLLRLLL : BTree :=
  .leaf [
    0x550e28c87c79530518c39dca9828465ce158c82a30e496344468871ab1a2232138958d031a21c243150b1191b46c68800000002082ed5a02e4c6060b9,
    0x19a226a02f472b40a31871895a0488d389b94a0cc41c22c6888d10e31634446427138e90a26438458d111a21c3810d8b1285336c68800000002082ed5a02e50609039,
    0x33445110de96c6886a10edca98195187c9b1a2234438cb5488c851de0214865c6a546c68800000002082ed5a03240609079,
    0xb1a21a223d82a6065461f2a56812234e29518c46507cab1a2232138a58434e141c941ad811585336c68800000002082ed5a03248609039,
    0x72829c0538aca9828c61cf5584329c0e7b63443444769b1a2232138ad8d031a21c28388806a89ba6c68800000002082ed5a0324c606079,
    0x19a224cc0f51634434447b195305460b9e58d10d111dad58c831a0e456344468871ba8c62340be658d111909c40055905a90d6ac68800000002082ed6212c4c6860b9,
    0x23a114cc0e38cd1126607a776108b8838e1ad085c41e9d58c831a0e476344468871cacc423443d3c5486a161c8ec4197110e462d41905a90d6ac68800000080182ed6212c4c6870b9,
    0x29416e221ce6c6886888f64ac21a708740b1a21a303b64a982a305ceaa3188d10f9b63444642716b1a22328388d8434e205c981098b1a88976c68800000002082ed621324c687039,
    0x58d10d111ed158432a30f992a60a119712b1a2234438b54e031829dcc389006d89ba6c68800000002082ed820324c606079,
    0xb1a21a223d9ab0865461f3654c14232e2b518c46507cdb1a22340b8aca4265381cc011a8d1285b36c68800000002082ed820324c608039,
    0x1634434607b7b1a21a223db1ad08d421f2ec6886888edea5644458791aa161c08b9e581951a21cc411832d2b5e86c68800000002082ed9212c4c5870b9,
    0x254c16540f6b634434447b595306260b8dca9830b09c6958c885a0ee96344468871bb1a2232838d54e031909dd010832ea91aa6c68800000002082ed9212c4c6860b9,
    0x2c6886a10f732a60b4607b8b1a21a223dc2a606e205ced57018d02e6f542c388873baa32234439bd88b0e205cd053080d272d46c68800000002082ed9222e445880b9,
    0x2ea82141b949ad410a61ca53a608886e531d44444372d5598222c394cad111161cb4025d0ee51c46c68800000002082edab240406890b9,
    0x58d10d421ef2c68868c0f77634434447bab1a0622c3a2d8d11110dd0ac6818886e4963444458722b1a0622c39058d11110dc7858090da5a9d2c6880000000208c9d19c2c40789079,
    0x1634434607beb1a21a223deca4349c05c1ec6888886e612a6428c8726b1a0634438f58d111909c742a1864d6a446c6880000000208cb109b304068a059,
    0xb1a21a843e0d8d10d181f02c6886888f7f290d46507089414e328398d8d11110dccac6888d10e59602d46426feb1a2232838fd8d031909c8010b40da549b2c6880000000208cb119c3044786079,
    0x2c6886888f85634444c874cb1a22221ba358d11110dc9c4158a5aae446c6880000000208cb13202a4860a099
  ]

set_option maxRecDepth 4096 in
private def certRLLRLLR : BTree :=
  .leaf [
    0x2a7088816e8f63444443747b1a2234439ad8d11110dca03a2088cb5b46c6880000000208cb13202a4c6080b9,
    0xa9c0622c3a4d4e11110dd3ec68188b0e9f63444443749a9c06221b94d8d111161ca405490ee5298ec6880000000208cb13232c40788099,
    0x1634434607c4b1a21a223e1d8d111321d36c68888b0e9563444443733b1a2222c39550e15110dc8010a84ec5498ec6880000000208cb13232c48786099,
    0x2a70888b0ea15384444374eb1a2222c3a5d8d11110dd22c6888d10e6d6344445872ba9c22340b9058d111a05c780a890dd5298ec6880000000208cb13232c4c788039,
    0xa9c0622c3a8d4e110a0dd46c6818530ea363444443751b1a06141b96d8d111161cb41a102d5da466c6880000000208cb53a12c406890b9,
    0x1634434607c6b1a21a223e2d8d111a21d4ec68888b0ea563444443737b1a2222c39750e150a0dc7802a10d3b5466c6880000000208cb53a12c4c6860b9,
    0xb1a21a223e3d8d111a21d72c6888886eab634444c873b68d81070bd4d4e110b41c78462d0516e446c6880000000208cc55a02a4860a099,
    0x2c68868c0f95634434447c9b1a2222c3ac58d11110dd5ac6888d10e7d6344444373a8cd41a843b2d0e151a05c80440b0cd57172c6880000000208cc55a32c40789079,
    0x2c68868c0f97634434447c8b1a223443aed8d111161d66c6888990e7963444443739b1a2222c397d4e110b09c8010a04ec509aec6880000000208cc55a32c48786099,
    0x2c68868c0f9b634434447ccb1a2222c3add8d11110dd6ac6888d10e816344444373d8cd422643b450e151a05c7842130cab6466c6880000000208cc56a12c406890b9,
    0xa9c22205bb058d11110dd8254c84232e096344468872db1a0632839ad8d111909ca0181829cb6346c6880000000208cd932030406080b9,
    0xb1a21a223e7d8d111321d9254c84232e0719a82223707b1a22344397531a11a21de42101af6aa346c6880000000208cd932030486060b9,
    0x1634434447ceb1a222643b2d8d11110dd7da3606540ef14c68468877ab1a22321393d8d111a21c841418b1e85336c6880000000208cd9320304860a039,
    0xa9c2222c3b454e11110dd9ec68888b0ec7634444437618d522168382d4e111a05c92a7018d10e6d6344465072bb1a22321394d8d111a05c88050b0cd4a98ec6880000000208cd93233044788039,
    0xb1a21a303e8d8d10d111f42c6888990ecd6344444376235c41988385c66a11161c22c4c18c84e1f4c68468877bb1a2232139558d111a05c8c054b0cc4a98ec6880000000208cd93233048787039,
    0x58d10d111f4dca508c84ec12a642119728a9c22344394d8d111a05c9c2118a5caa346c6880000000208cd95a0304060a079,
    0xb1a21a223e9274c0e221ea558c84630e56d1b022e07a9a9c22344395d8d111a21c94141a11d85336c6880000000208cd95a0304860a039,
    0x2c68868c0faf634434447d4729423283b1ca982d421cd4d7106604ef319a83302765b1a2234439558d111a05ca4054b0cd4a972c6880000000208cd95a33044786079
  ]

private def certRLLRLL : BTree := .node 18 certRLLRLLL certRLLRLLR

set_option maxRecDepth 4096 in
private def certRLLRLRL : BTree :=
  .leaf [
    0x58d10d181f5ac6886888faa9d3038817ac95305a8439b1ae20cc41dea33506620ec96344464272fb1a22344395d8d111a05c98540b0cc4a972c6880000000208cd95a33048787039,
    0x254c84e10fb3634434607d9b1a21a223ec394a11a05d98d6a07084e1aac60b88873635c41c283bdc66a0e045d9a94e08c14e1b4c68468877ba9c0632839b58d111909cb055080cb4a98ec6880000000208cd96233048787039,
    0x16ac0e141f619aa06444fac6a7044c872f6a9819113e83aa111321dd5c5488ca0f2311ac3850766aa322308bbad88b11a21c20420e0d2b7386c6880000000208cd96a12c407070b9,
    0x19aa070a0fae5ab033027d7729423283b44a9910b41cb654c88584e5d19a842c2768b1a2232839758d111909cb4420b0d2b6466c6880000000208cd96a130446860b9,
    0x2c68868c0fb7634434447da751103853b8570231829e84215905c95266c6880000000208ced09b2a4c786059,
    0x2c6886888fbd2b40a1197149532118c393d4630e141ce8414269976446c6880000000208ced5a02a486090b9,
    0x2c6886888fbf634444437699532118c39458d031a21ca43b10054b1b46c6880000000208ced5a02a4c60a079,
    0x1634434447e07610917038a588b0e221d042b1805cb1266c6880000000208ced5a02a4c786079,
    0x58d10d111f7656814232e272a64231872a8c544a8c3b6531a11a05e70414269976446c6880000000208ced5a02e406090b9,
    0xb1a21a223ee4a9824469ce254c84630e5763444642738b1a06344395d8d111a21cc0094d08a91b2ac6880000000208ced5a02e4c60a039,
    0x1634434607e8b1a21a223f2aa606d421f26c6888886ed46b883508779b1a2234439f58d111a05ccc40434d557172c6880000000208ced5a32c40789079,
    0x2c68868c0fd3634434447e154c0da843e54ad02cc09c64d7106a10ef5518c388873eb1a2232139cd8d111a05cc411034d450976c6880000000208ced5a32c48789039,
    0x2c68868c0fd5634434447e474c418853bb56620e205c480d5d05a99466c6880000000208ced5a32c4c587079,
    0xb1a21a303f5d8d10d111f8d58438990e7b2a60b310735b1a2232139d54e031a05ca411434d554972c6880000000208ced5a32c4c786079,
    0xb1a21a303f658d10d111f89ca0a8ca0edce9883310779a5a81c283e654e031a21caac6508d10e843314428d35b8ac6880000008018ced5a32c4c787079,
    0x58d10d181f9ec6886888fcd2b40b31071895a0598138b9ae20d421deec6888d10e7ee0a527017b2a63423443ced8d111a05cc8044b0ec4a972c6880000000208ced5a32e44789039,
    0x2104a5e95266c6880000000208ced5a53e4c587079,
    0x18b0a80a6e9ee5054053751a1c463283a8d8c231941d3c084a0d5ca972c6880000000208ced5a54640787079
  ]

set_option maxRecDepth 4096 in
private def certRLLRLRR : BTree :=
  .leaf [
    0x336051941d25ca428d10ea2e5444688729a5c423443a8d8ca11941d26a7018d10e523314188ea5b8ac6880000008018ced5a5464c787079,
    0x2c68868c0fdd634434447edb1a2222c3b658d11110ddad58c85190e576344464273ba9c2234439b58434e205cc4095d09a9096ac6880000000208ced6212c4c68a039,
    0x953053843f958d10d181fcac6886888fdeac21c68874095305c0539e4a982e221cdaa31870a0e816344464273cb1a2232839b58d111909cd011454d35098ec6880000000208ced6232e4c787039,
    0xb1a21a843f9d8d10d181fc6c6886888fe0ec21468871c7610a340b8dba620e205deeb3107110e395988388171bae10a340bbdd8ca11a21d12c6508d02e8629a044d35498ec6880000008018ced6232e4c788059,
    0x1634434607f8b1a21a223fbd8d111161dbac6888886edb2a6444c872eb1a223443a058d111909cdc030b0d2b5466c6880000000208ced6a12c406890b9,
    0xb1a21a303fcd8d10d111fd8d4c46620f94e2a440537918c546109bb54a1951321d08038e0ea913a6c6880000000208ced6a12c4c5870b9,
    0x953059503fad8d10d111fd654c185a0e7b2a6444c872db1a2232139ed8d031a05cb463080eab9466c6880000000208ced6a12c4c6860b9,
    0xb1a21a303fd58d10d111fd0d4c46620f92ac6442d072ea5a81c283e4d4e031941cbac6508d10e8a21a0631ab5466c6880000008018ced6a12c4c6870b9,
    0x2c6886a10ff92a60b4607fbb1a21a223fdbb084e141c61d5088c84eeb59883842718ae2063283bad88b0e205d0c42880ea6ab86c6880000000208ced6a22e445880b9,
    0x18b0a8116e92e5054053749a1c463283a4d8c231a21d2411418d2b9386c6880000000208ced6a640406080b9,
    0x336051a21d3dca428ca0e9ee544468872da5c423283a7d8ca11a21d3ec6818ca0e5a21a01b13d5c46c6880000008018ced6a6404c6080b9,
    0x222c70a0df22c6888990edeec2123187a4aa1623213e5ca1165381c842b0805cb5266c6880000000208ced8202a4c786079,
    0x1414b7102e7d10acc61173e8856632139faa6071a21cfa568170a0e7f2b40b80a73e35c41c4439658d111a21cfea31870a0e7d6344464273ea5c0a328396580b4e109cb00aa105a7aa32c6880000000208ced8a32e44789039,
    0x1634434447ffacc41c08bbf454170b09f68058a0cd913a6c6880000000208d013202a486060b9,
    0x2c6886888ffd6344464275fb1305c283a9531a11909ef4416905a6e446c6880000000208d013202a4860a099,
    0x2c688688900163444642760b1a223443a8d8d031829d1c310888cb5b46c6880000000208d013202a4c6080b9,
    0x2c6886888ffb6260b80a746b1a223213a358d111a21d0410d8b1685336c6880000000208d01320304860a039,
    0x163443460805b1a21a2240158d031909d9ec6888ca0ec35380b8817bcb1a063283a758d111909d20404b0d55298ec6880000000208d013232c40788099
  ]

private def certRLLRLR : BTree := .node 18 certRLLRLRL certRLLRLRR

private def certRLLRL : BTree := .node 36 certRLLRLL certRLLRLR

set_option maxRecDepth 4096 in
private def certRLLRRLL : BTree :=
  .leaf [
    0x163443460806b1a21a22400d8982e109d92c6888ca0ec56260b881753a5c09c213dfd31a11941ef811038d4549aec6880000000208d013232c48786099,
    0xb1a21a30403d7103110dffeb31070a0f075a8438117968a82e1683edba0c4c429e841103cd5509aec6880000000208d013232c48787039,
    0x163443460808aa3223053ffaa6070b41cbdd3106a10e195a84385079bacc41c283c1570851a21dfec6508d10e62308da08d263aac6880000008018d013232c48787099,
    0x163443460809a9c05c21402d8d111941d8ea7017102f776340c650750b1a223213a4d8d111a05d081143ad55098ec6880000000208d013232c4c788039,
    0x163443460804b1a21a22401d8982e141d96970270a0f816260b84274cb1a223213a54a0a71305d0811288ec48976c6880000000208d013233048787039,
    0xb1305384405d8d10d18202ec68868890156260b850766b1a223443b352e04e141f06c4c17014e9b4c6846887c1b1a223213a6d8d111909d0c116c0d348972c6880000000208d013a32e4c787039,
    0xb1a21a84406551911942022a8c88c8500eec21468170d74c41c40b86d6a10e221e66b3107102f095c40c688799ae10a340bc258d111941d12c6508d02e6819820ad348996c6880000008018d013a32e4c788059,
    0x16344346080da9c21c2140158d111941da2a7087102f756340c65074bb1a223213a7d8d111a05d1411230eaa542ec6880000000208d014212c4c68a039,
    0x2c68868890286b4202e27a78856444cc24d70851a05df40ada051913a6c6880000000208d015a02a48606099,
    0x58d10d11204ec6888d10ed69d30308c7a9b1a223443ae58d111a21d38416a0596e446c6880000000208d015a02a4860a099,
    0x163443444816a9c05c40be1571031909e580aca08d92b46c6880000000208d015a02a4c606079,
    0x2c688688902ae5284443760b1a223443a7d8d111a21d30351006cb1b46c6880000000208d015a02a4c60a079,
    0x668899814084a9825461ce254c82a30e5f4a703850757b1a063443a4531a11a05ef42145a596a446c6880000000208d015a02e4060a099,
    0xb1a21a22407cad028c61c4dca508990ecb518c3850785a63423443dfd8d031a21d1c29880cd8ab46c6880000000208d015a02e4c6060b9,
    0xb1a21a22407394a11321d92c6888c84ea96340c68874ba63423443e04a4348b81c1c0b910d592b2ac6880000000208d015a02e4c60a039,
    0x2c688688902563444642769b1a063443a4d8d111a05d1829880ccaa346c6880000000208d015a0304060a079,
    0x58d10d11204654c12a30e752b40a318714a8c61c283c4d8d111a05d1c2184ce9aa346c6880000000208d015a030486060b9,
    0x58d10d112042c6888d10ed963444642755b1a223443a84a4268b81c8410da11585336c6880000000208d015a0304860a039
  ]

set_option maxRecDepth 4096 in
private def certRLLRRLR : BTree :=
  .leaf [
    0xb1a21a3041033444c18a071ca0a80a6edd4b50465075ba9c05c443e1c5417084df6c404b0d557172c6880000000208d015a32c40787079,
    0x2c68868c10436344344481795305a80b9e4ad02d405c653a606540f596344468875da8c61c40bc6d8d111a05d201b280d4509aec6880000000208d015a32c48786099,
    0x2c68868c1044cd1132a08177610a16838e2a606cc41f2d3a606540f57542c465078cacc41c443c5570851a21e02c4198d10e101ba2c08a263aac6880000008018d015a32c48787099,
    0x163443460823b1a21a2240c58d111909da9ca5088b0ec763444642756b1a223443a6d8d111a05d2411438d554972c6880000000208d015a32c4c786079,
    0x16344346082466889a3040c394151941db5ca5088b0ec34b50465075aae2063283ccd4e02e221f12c6118d10e482ba04c8d25b8ac6880000008018d015a32c4c787079,
    0x33444cc42076c68868890332a60b50873b95a05a80b8b9ad40d421c36c6888d10ebd518c388178fa63423443df58d031a05d3858480d44a1aec6880000000208d015a32e44786099,
    0x58d10d18206ec68868890352b40b50871872942260bb354630e221e3ac6888c84eaf4c6846887c1b1a063443a84a4351305c201b280d4489aec6880000000208d015a32e4c787039,
    0x16344346081fb1a21a2240e2b0870b41cf553036604f9363444642758b1a223443a558d031a05d3c11438d554972c6880000000208d015a33044786079,
    0x2c68868c103d6344344481d5610e2643a02a606cc41f2aa3187110f2163444642759b1a223443a5ca4271305c900c4b0ec4a972c6880000000208d015a33048787039,
    0xb1a21a3041433444c18a098d4c46222f934b504650758a9c05c283e2c5417084df68050b0cab5466c6880000000208d016a12c406870b9,
    0x163443460829b1a21a22412d8d111909db5ca5088b0ed16344464275ab1a223443a9d8d111909d44050b0cab5466c6880000000208d016a12c4c6860b9,
    0x16344346082a66889a30412b94151941da9ca5088b0ecf4b504650756ae2063283cdd4e02e141f1ac6118d10e442440b0cab5466c6880000008018d016a12c4c6870b9,
    0x163443460827b1a21a224134a9831321cf6c6888c84edd6344464275bb1a223283a958d031a05d444a880caaa466c6880000000208d016a130446860b9,
    0x58d10d1120b1a3604c42f9f63444681754a9c21c283dd58982e221d28356810a95b46c6880000000208d018202a4c60a079,
    0x11163888705aa98182e2738aa322340be258194e141c94294805c6d286c6880000000208d018202a4c786079,
    0x58d10d1120ae54c12a30e2563444681755a9c21c283ddd8982e221d182b0805c6ac46c6880000000208d01820304060a079,
    0x222c711620be21597022fc8ec2127017a4aa1623283c4551911a21f08670806c57266c6880000000208d018222c40787079,
    0x2c68868c10636344344482e50d6032a3afd51911a21f0c05530cd91566c6880000000208d018232c4c587079
  ]

private def certRLLRRL : BTree := .node 18 certRLLRRLL certRLLRRLR

set_option maxRecDepth 4096 in
private def certRLLRRRL : BTree :=
  .leaf [
    0x163443460832b1a21a22416b8294a10ddb254c86a10e1963444688757b1305c40ba6d4e02e109eec1d600d654972c6880000000208d018232c4c786079,
    0x163443460830b1a21a22417ab086cc41f3153038584e7563444688759b1305c443a654e02e109ee850630d157172c6880000000208d018233044786079,
    0x109cb110e0e9d8424630f0ae508b3028495616088d3c4570851a05e282b050c991266c6880000000208d0182a2a4c6860b9,
    0x29ca540e0e5d8424630f0cac2c111a787a5311c213ad529c0e109d70294305c2d286c6880000000208d0182a2a4c786079,
    0xb1a21a2241b2a6065381e3d58582234f0b6260b850757b1a223443ab58990e141d54311508991b46c6880000000208d0182a2a4c788059,
    0xb1a21a2241aaa6065381e3558432234f136260b850754b1a223443ac58990e141d642d0306d8b346c6880000000208d0182a3040788059,
    0xb1a21a22419ab0868c61e39531829c0f1d5181b85078eaa1623443c7584351a21c04115a09ca5a32c6880000000208d0182a304468a039,
    0xb1a21a2241a2a6065381e4158434630f21518c3850790aa1623443c8584351a21c08115a11d85a32c6880000000208d0182a3044788039,
    0x58d10d1820eec6886889070e98844c1788a5311c283add29c0e029d54211d0ec35266c6880000000208d0182d2c4c587079,
    0x254c865410736344344483995a05a843af4a9911321d6a56886a02eb96260b88175eb1321c443ae58d111a05d6845430c951386c6880000000208d0182d2c4c5880b9,
    0x58d10d1820f2c688688906ee98844c878bae10a3443c5ba428cc09c0c210d06c7522ec6880000000208d0182d2c4c687039,
    0x2c68868c107a4356429883c76109a843c72b0b0cc41e3158586620f175c21468878ca8c0dc283c5d6620e221e3a54196a10e16245580c955466c6880000008018d0182d2c4c6870b9,
    0x254c165410756344344483a95a05a843aeca9831321d6cd4e08584eaf4b424650757b1321c40baed8d111a05d6c58830c94ab86c6880000000208d0182d30445880b9,
    0x2c68868c107f6344344483e95305460b8d346c09c21f4694e07110eaf6344464275ca9c21c443de58982e205d48050b05ab5c46c6880000000208d018a12c4068a099,
    0x88b1c45884088565c08bf52a6065c41ceec6888c84edf542c461178baa322308be358194e221c98408b05ab5a86c6880000000208d018a12c40787099,
    0x163443508844b1a21a3042158d10d112104d6848ca0f96a1ac1684765aa1623443c5551911a21f14550805a72d46c6880000000208d018a32e44588099,
    0xb1a21a84422d8d10d18210ec68868890812a60b81171b95a05c053a04a990e205c36c6888d10ebd6344465075db1305c08ba9d4e02e029ef04a8805a72a86c6880000000208d018a32e44786099,
    0x16344346084605ab140cc1daa6065c41e294a0b5017092e988270878fa5311c08bab529c0e141d74588305a2ea86c6880000000208d018ab2c40787099
  ]

set_option maxRecDepth 4096 in
private def certRLLRRRR : BTree :=
  .leaf [
    0x16344350884895305a30423d8d10d11211cd68470a0eb26b503881758a5311c443ac529c0e109d64550305a92d46c6880000000208d018ad2e44588099,
    0x29ca1181be82ae021989bfe23583184fa0d53034447d0aa322340be84a832ca81bfc3a6008cd2a66c6880000000208d01aa02a4c6860b9,
    0x2c68868890936344468876f8e846141bd8ca1165a81c742b0805c6d286c6880000000208d01d202a48786099,
    0x2c68868890946b88346072d8e84602d3efc75030869f7c0b1069c2e546c6880000000208d01d2f4640608099,
    0x35c4110e3fea86861331ff40d7506c8d346c6880000000208d01d2f52a0988059,
    0x35460189c00264580a8e000094586a85b46c6880000000208d01d2f569098a059,
    0x10d4b0b42034d4e031a101b4a8c28c880d688b2264406a668853820354a4345c101a211452ec8996ac6880000008018d01d2f569c9070b9,
    0x35c4210d3ff440d60c69ff8096888d8d346c6880000000208d01d2f5a90988059,
    0x10a3aca82010d4e070a10134388b888804508adc4440226688d182025ca0a654100814a058ca29c66c6880000008018d01d2f5a9c9070b9,
    0x223551624051a9c0ca8202a95185191014a115b0a180a88d0d460c0535488ca12028072308c2ed46c6880000000208d01d305a948080b9,
    0xc4eb88880b35c421684041ae210b4201e95185191016d11642d0808688b2168403c6294e22202d3a0c51910162a102d8c2eb46c6880000008018d01d305a949880b9,
    0x32254138611e94e04e110611d08c6427e2aa322340bfb551911a05fd0085d05d55c46c6880000000208d01d314040608099,
    0x206c7130611e3a118c84fc71d40c6427f59584542c39d4ad02a161cf4441d05d55a86c6880000000208d01d314040788099,
    0x58d10d18212d1163298908e6b5038427298e8463283f5d51911a21fd46a4065c4e546c6880000000208d01d314644588099,
    0x2c68868c109888b1c4c884815c45c4439b474231941fb294e04e03087546446887faaa3223443fccac22e221cfa56817110e801c06886a6ab86c6880000008018d01d314644788099,
    0xd8d03034ffe2c4c88537ff888acb814033468919420180aeb05a46446c6880000000208d01d31549090a099,
    0x889d2d090066b50465080570528b50401c7415190a0140b2505c45b46c6880000000208d01d3154a0808099,
    0x151d8c850022b889710801888acb88400c7415190a00408e305a46546c6880000000208d01d31569480a099
  ]

private def certRLLRRR : BTree := .node 18 certRLLRRRL certRLLRRRR

private def certRLLRR : BTree := .node 36 certRLLRRL certRLLRRR

private def certRLLR : BTree := .node 72 certRLLRL certRLLRR

private def certRLL : BTree := .node 143 certRLLL certRLLR

set_option maxRecDepth 4096 in
private def certRLRLLLL : BTree :=
  .leaf [
    0x21c5626440610e2b1306030d8d051910186c6828c180ca5c41c4440652e20e206031c22a8991018e11544c180c8cd0946440646684a306031ca427111018e521388180c15ca2885a45c46c6880000200818d01d3156a090a099,
    0x151d2e050042b88c650802888acb8840147415190a0080bb511a45b86c6880000000208d01d315a94808099,
    0xb13062643cb58d111a21e58382e05cb1266c688000000020969d09b2a4c686059,
    0x589831321e62c6888d10f2f63444443792b1a22221bb9570151829c740764055b9c46c688000000020969d09b2a4c68a059,
    0x58d031a21eeec6888990f756340c283793b1a22221bb9d8d030a0ddc0076405da9c46c688000000020969d09b2a50689059,
    0x16260c4c87999422e260bedd8d111a21e6654198d02fb6cd8126607ad665411703d6d66210b41c7ab8428ca0e3c2974308cb122ec688000000801969d09b324c68a059,
    0x2c6818d02f79634444c87bcb1a0614c3ca58d11110de52c6818506ee963444458774b1a0614c3b8d8d11110ddc452110d54e466c688000000020969d09e2c406890b9,
    0x2c4c18982f356260c283795b1a223443cd58d111161e56c4c18506eeb63444458775ac44616138fd70151941c7c1c240f255ca6c688000000020969d09e2c4c6860b9,
    0x16260c4c879b9422e260bed58d111a21e6e54198d02fb52a60c4c179195a22340bc8d66210b41c82b8428ca0e402b300a9c95266c688000000801969d09e2c4c6870b9,
    0x2c21a8990f05610d4283776b1a223443c158d11110ddd811640cda9c46c68800000002096b109b2a4c68a059,
    0x58d111321efec6888886f396344444377cb1a223443bcd7015102dc741a1870d6a446c68800000002096b109b304068a059,
    0xb1a222643e058d11110def6c6888886efb6344468877aad18234438ed8d031a05dc01a208cd8d266c68800000002096b109b3050686059,
    0xb086a2643c1d84350a0ddfac6888d10f076344444377eb086a1613b858d111909dc05118a5c8d2a6c68800000002096b109b324c686059,
    0x2c21a8990f09610d428377fb086a14c3bbd8d111a21e12c6888886eff63444458777b086a1613b8d8d111909dc410a40ca55ca6c68800000002096b109e2c4c6860b9,
    0x58d111321f06c6888886f7d6344445879db1a2222c3c0d8d11110de02c6888d10ef75a30468171fae02a22c38fd8d031a05dc40aa40ca4ec66c68800000002096b109e30446860b9,
    0x58d111a21f16c68888b0f87634444c87a1b1a22221bcf58d11110dde0215825aae446c68800000002096b13202a4860a099,
    0xb1a223443e358d111161f12c6888886f85634444c87a266c09981384d0e15084dbf43810256aa3c6c68800000002096b13203248606099
  ]

set_option maxRecDepth 4096 in
private def certRLRLLLR : BTree :=
  .leaf [
    0x58d111161f22c6888d10f4f634444437a4b1a222643c522e50118df3808b0cd1b6346c68800000002096c55a02a4860a099,
    0x58d111321f32c68888b0f93634444437a5b1a223443c6a31d00a71f3c0360a8ca9b46c68800000002096c55a02a50609079,
    0xb1a222643e6d8d111161f2ac6888886f4d63444688790b1a22221bc4d0e151941bf4511825caa346c68800000002096c55a03240609079,
    0xb1a2222c3e5d8d11110df1ec6888d10f51634444c878bb1a22221bc454e110345c181158b19aa346c68800000002096c55a03248606099,
    0x1d3108990e50ea3042c272775422168393d62231829cd4414385dad286c68800000002096d909b2a50706059,
    0x953222643bd4a4351305e7254c88584ee763444688779b1a223213bb58d111909dc80bb065d6a446c68800000002096d909b304068a059,
    0x1d3108990e56ea3044c872eb1942221bc8baa110b41ca8b9504c42f5b5850c650736ae04630539bd71031845ccc4408aeaa9b32c68800000002096d909b324070a059,
    0x95322260bbdca9910b09dde521a8990f3b2a6442d0774953221613bad80b51a05e76c6888d10ef763444650777b1a223283bad8d111909dd011710d54e466c68800000002096d909e30446860b9,
    0x1634444587d0b1a22221be758d111321eada94808c6e034b81380a70e86a61464391d8d111a21dd40308a9eaa346c68800000002096d932030486060b9,
    0x2c68888b0fa3634444437cfb1a222643d658d11110dea599506842e130d4c28c8722b1a223213bc58d111a21dc86a1889e85336c68800000002096d9320304860a039,
    0x16ac08b81f5ec68888b0fa8d5300853773563219883b058d111a05de0511825caa346c68800000002096d95a0304060a079,
    0x1634444587d5b1a22221be92b190cc41d8654c881a2f9ccc5428197aaa9c22344384d8d111a21ddc181c099aa346c68800000002096d95a030486060b9,
    0xb1a2222c3eb4a9910345f4d3a6011a2ee4ac64331076345ca03313e758d111a21dd8511889d85336c68800000002096d95a0304860a039,
    0x66a814643ebd8d111161f5ec6888886fa72a6440d17cf463a044cbe7d4e111a21c2803088ad89b46c68800000002096d95a03050606079,
    0x58d111321f6254c88d02faacd11285879d56321c443b3ca9911a05f4195284e02f570d4c2858723a9c0632138858d111a21dec221d11a264aac68800000002096d962130446860b9,
    0x2c6888990fb32a6446817d75286542c399d8d11110deb558c87110ed10b5418c276186a6142c39158d111a05de4214371aa642ac68800000002096d9621304468a039,
    0x4a9911a21f6654c88d10fad2a6446817d42ea81c40bbbca9911a21f46a3188d10e190b5418c2762a9c06328388d8d111a05de802a871a254d6c68800000002096d96213050687039,
    0x953221683d6b46c0118ddc8baa05190fab2a6440d17a985aa0c4c3b154e111845c1c11088ad89b46c68800000002096d98203050606079
  ]

private def certRLRLLL : BTree := .node 17 certRLRLLLL certRLRLLLR

set_option maxRecDepth 4096 in
private def certRLRLLRL : BTree :=
  .leaf [
    0x94b0a260bcb58ca11a05e580d5d05c95266c68800000002096ed09b2a4c686059,
    0x4a9831321e0e52138982f7b2a6444c1773b1a223443c158d111909df0072066da9c46c68800000002096ed09b2a4c68a059,
    0xe94233027c27610a2643a3d70231829d300958a5cb1266c68800000002096ed09b2a4c786059,
    0x4a0a71321f0256818584efd2a6444c1772b016a3443dfd8d111909df4072066da9c46c68800000002096ed09b2a50689059,
    0x74a11a843e358d11110df69d8428990e965ca822237adac4463053a7570231941d4c0548acaa9b32c68800000002096ed09b324c58a059,
    0x1296144c879b74a11a843e2bb0851321d21d88185a0e6759884688748b19423443cdd68c0e221f16b5088ca0e662b808a8cb122ec68800000080196ed09b324c68a059,
    0x250538982f832b40c2d077f95a061613c04a9911321dd6c05a8d10f8363444650780b1a223213bfd89831a05dd411690d24e466c68800000002096ed09e2c406890b9,
    0x74a119883e258d11110df6dd8428990ea163444642791ac4463053a4570231941d3411610d255b86c68800000002096ed09e2c4c5870b9,
    0x254c18982f092a60c2c27819484e2643df4a9911321dd2c05a8d02f7d63444688784b1a223283c0d8d031a05dd011210d255ca6c68800000002096ed09e2c4c6860b9,
    0x1296144c879974a119883e1bb0851321d39d8818990e6f5988468874eb19423443ccd68c0e141f0eb5088d10e6e21a1889d95266c68800000080196ed09e2c4c6870b9,
    0xec05460a747ae046308ba3571031a05c9c2104a5ab3266c68800000002096ed11c2c40787079,
    0x7442a3213a93b0151941d41d5088d02e555888c642750ae0463283a9571031a21ca80548acaa9b32c68800000002096ed11c324458a079,
    0x7442a340ba53b0151941d2dd5088c84e5d5888c64274bae0463443a5571031941cb803888d555b86c68800000002096ed11e2e445880b9,
    0x58d111161f86c6888886f612a6442d07cea8c61c283ab58d111a21dfc11456996a446c68800000002096ed5a02a486090b9,
    0x1634444c87f4b1a2222c3f158ca11a21e4c43480d595b46c68800000002096ed5a02a4c606079,
    0x2c6888990feb634444587e372829405b8aab190c445d8053080d4b1b46c68800000002096ed5a02a4c60a079,
    0x2c6888990fed634444587e472829405b8a58c231941e480b1825cb1266c68800000002096ed5a02a4c786079,
    0x58d111321fdec68888b0fcacd1134447a5953221683e7d8d111a21e340308aaca9b46c68800000002096ed5a02a50609079
  ]

set_option maxRecDepth 4096 in
private def certRLRLLRR : BTree :=
  .leaf [
    0xb1a2222c3f333444540de8e54c885a0fa16344468878ea6341c40b8758d111a21e0011456996a446c68800000002096ed5a02e406090b9,
    0x953061683f6d8d11110df7158c86620ecf63444642785a9c06340b84d8d111a21e0419500d191b46c68800000002096ed5a02e4c6060b9,
    0x953061683f74a9830345f7caa1c1194f8eac643310768b1a223213c358d111a21df0518888d89b36c68800000002096ed5a02e4c60a039,
    0x1634444587e7b1a22221bee974290345e9a54c885a0fa36344468878fb1a223213c3d8d111a21df458d805285336c68800000002096ed5a02e50609039,
    0x58d111321fe2c68888b0fd0cd1144437a6b1a223443c833604d111c24616825c6a546c68800000002096ed5a03240609079,
    0xb1a2222c3f4d8d11110df78ba146222f4b518c3850758b1a223213c458d111a21df858d805591336c68800000002096ed5a03248609039,
    0x1634444c87f9b1a2222c3f558d11110df80aa1c7110f94558c464272fa5a81c213c7d8c231941e5458880caa9b32c68800000002096ed5a0324c58a079,
    0x4a9830b41fd6c68888b0fd7634444437dfb1a223213c4d4e031a05c2840a826a89ba6c68800000002096ed5a0324c606079,
    0x1634444c87fab1a2222c3f62a6068c62109ca0a70a0e32ac643310764a5a81c283c6b1614e141c46c6508d10f28298014ad91b2ac68800000080196ed5a0324c60a079,
    0x2c6888990ff6e505221c713ae206305390d8c231a21e5c2b1805c52a66c68800000002096ed5a22c40787079,
    0x4a9831321fed53034e11056ea8435017cea5a81c08bc2d8c231a21e603103252b1566c68800000002096ed5a22c50587079,
    0x1634444c87fc54c0d380c1f39414d181c61d5086a02fa14b50384278eae206328391d8c231a21e6845480cd49b32c68800000002096ed5a2324458a079,
    0x1634444c87efb1a22221bf6d8d111161ec958c87110ec3518c388175aa9c22340b8858d111a21e10295805a9096ac68800000002096ed6212c4c6860b9,
    0xb1a222643f84a9831a05f899a220cc4f4f03548899849b19423443cc58ca11a21e58589805a90976c68800000002096ed6212c4c687039,
    0x1634444c87f154c0d464418bb0851321dad58c87110ec55988468875c8a90d42c39358ca11a21e66c6508d10f2e2a81d05a9096ac68800000080196ed6212c4c6870b9,
    0x1634444c87f295306340bf5a94166261ce6c6888886f62ac643888763b1a223213c558d111a05e08589805a90976c68800000002096ed6212c4c68a039,
    0x254c18d10fe5634444587ee95306340bf1b34451909ea2a3187110eb76344464278ba9c22344388d8d111a05e0c589805a88976c68800000002096ed621324c687039,
    0xb1a222643f9ca9831a21fb1530351910891d08c65071c5282dc4439e2b190e205d9ac6888ca0f195988468175dae10a340b9658ca11a21e6ec6508d02f341ca0e08b8d236c68800000080196ed621324c68a059
  ]

private def certRLRLLR : BTree := .node 18 certRLRLLRL certRLRLLRR

private def certRLRLL : BTree := .node 35 certRLRLLL certRLRLLR

set_option maxRecDepth 4096 in
private def certRLRLRLL : BTree :=
  .leaf [
    0x953061683d958d11110decd58c86222f55518c385075ab1a22340bc2d80b51941ef80345ad191b46c68800000002096ed8202a4c6080b9,
    0x2c55214c3d458d111321ed6c6888886f692a6442d07aab1a223443c558d111a05e18094525291b46c68800000002096ed8202a4c60a079,
    0x162a8c151e92c6888990f6cec213310811aa161c213acd81951941df8096825cd5266c68800000002096ed8202a4c786079,
    0x142b86261f36568185a0ff12b40c0d17de953221683d4d8d111a05e1c0b1825ab5c46c68800000002096ed8202a50609079,
    0x38294a161c5a568185a0fef2b40c0d17ddb1a22340bc4589831a21de0511825ca9c46c68800000002096ed8203240609079,
    0xa981b0a176f4458d9423e458d111321eddd842662103c5ca8328470caa161c40baed81951941dfc58900c9a9b32c68800000002096ed820324c58a079,
    0x4a9830b41ec511630546f8f2a60c2d07b5b1a223443c5d4e031829c1c409026d89ba6c68800000002096ed820324c606079,
    0x88564a7039cc62a28b81c5654c181a2f69518c385075bb1a22340bc4d80b51941ef469680d285b3ac68800000002096ed820324c608039,
    0x58d111321ee1d8426a0301f542c3850755655119113bc581951a21e0c2d2805c57266c68800000002096ed8222c40787079,
    0x1c14a4446e252a60c4c87b875422260bafd81951a21e080b0625cb5266c68800000002096ed8222c50587079,
    0xe0a5444371ab1a222643dcbb084d42206dd5088982ec5542c388875caa322344387d81951a05e1005688c949b32c68800000002096ed822324458a079,
    0x221594e10e7f2b40c6887e195a06340bf34a9911a21eaec6888ca0f1d518c38817568550d460b91d80b51a21f04551805aa5c2ac68800000002096ed8a12c406890b9,
    0x221594e02e7d18a8a70171695a063443f4cad031a05fa254c88d10f596344465078fb1a223213c6d80b51a05efc589805a85a36c68800000002096ed8a12c50689039,
    0x1414b5182e7c88b197027cd95a063443f3cad031a05f96a3187110eb1634446427908550d464391580b51a05f00509891aa5a32c68800000002096ed8a13244689039,
    0x2521a8990f2f290d42c279cb1a223213ce58d111a21e5c0b0e0cda9c46c688000000020970109b2a4c68a059,
    0x250538990f772909c2c27bdb086a340bbb58d111909e4860c666d6a446c688000000020970109b304068a059,
    0x4a0a71321eea505a8982f252b40c4c177eb016a340bbe58d031a05e4c094d0cc8d266c688000000020970109b3050686059,
    0x9486a2643cc4a4350b09e4e56818982efb602d468177db1a223443cc58d111909e4c51b0a5c8d2a6c688000000020970109b324c686059
  ]

set_option maxRecDepth 4096 in
private def certRLRLRLR : BTree :=
  .leaf [
    0x2521a8990f35290d42c279495a06260bc04a4350b41e76c05a8d02f016344465079db1a223443cd58d111909e50050e0ca55ca6c688000000020970109e2c4c6860b9,
    0x250538982f79282d44c17959484e1683df4ad031305dfec05a8d02f03610d4688777b1a223283cad8d031a05e50054d0ca4e466c688000000020970109e30446860b9,
    0x2c68888b1003634446427a9b13063283e3531a0e109cc0216825a6e446c68800000002097013202a4860a099,
    0x58d031322016c68888b1005634446427aaa9c21c283ca58d031829e7c11018aca9b46c68800000002097013202a50608099,
    0x58d11116200ec6888886ffb6260c60a7cea5c09c053bed8d111a21e5408c8a8eaa346c688000000020970132030486060b9,
    0x58d111162012c4c18c14ffd6260c60a7c2b1a223213cf58d111a21e4808d88ae85336c6880000000209701320304860a039,
    0x58d11116201ac6888886ffd6260c60a7cfb13063283e2d2e04e029df060c426eaa346c68800000002097013203248606099,
    0xb1a22264406d8d111162026c68888870015380b888793b1a223213d058d111a21e4c4185c5689b36c6880000000209701320324c608039,
    0x1634444c880ab1306321401d89831909f42c6888ca0f574b813842780a6341c2839958d111a21e68215d05a9094ec68800000002097013a12c4c6860b9,
    0x1634444c880bb130632140358d111941eb2c4c18c84f891505a858731b1a223213d0d8d111a05e5c215d05a9094ec68800000002097013a12c4c68a039,
    0x2c4c18d110176260c650804b1306321400d89831941f46970270a0f036260c6427c3b1a223213d158d111a05e6008a845a8c9bac68800000002097013a1324c687039,
    0x2c68888b102f634446887b14e98016a3b958d111a21e9c15900e9b6346c68800000002097015a02a4860a099,
    0x2c688899104b634444588186a98032a3b9d8d111a21e84210226cb1b46c68800000002097015a02a4c60a079,
    0x58d111162064aa1c0998f8f634446887ad81aa4a8c3b5d31a0e205cc00b2025d6ac46c68800000002097015a02e4060a099,
    0x2c68888b10356344444380e66888b813d1b34449c21e76c6888c84f474c683888732a9c05c40bcfd8d111a21e74094888d89b46c68800000002097015a02e4c6060b9,
    0xb1a2222c40dd8d11110e03d4a194e10e674a7038507388a82d464398d8d111a21e7009508d585b2ac68800000002097015a02e4c60a039,
    0x2c688899104d6344445881c7282930638ad8d111a05e7808d826caa346c68800000002097015a0304060a079,
    0x16344445881db1a22221c0858d111a21ecac6888c84f61518c38507a6a9c21c443cfd84351941ddc18d80a9aa346c68800000002097015a030486060b9
  ]

private def certRLRLRL : BTree := .node 18 certRLRLRLL certRLRLRLR

set_option maxRecDepth 4096 in
private def certRLRLRRL : BTree :=
  .leaf [
    0x58d11116207ac6888887022a5059710739b1a223213d2584351941dd851828d585336c68800000002097015a0304860a039,
    0xb1a22264413d8d11116207ec6888887024cd1138427a5b1a223213d2d4e10e221e80094888d89b46c68800000002097015a03050606079,
    0xb1a2226441458d111162081ca0a60a8e334b503850719a9c05c443d0b14a8c231e8442880eaa9b32c68800000002097015a0324060a079,
    0x163444458821b1a22221c09b34451321ea0ba146620f4b634446887a8a8c61c283d2d8d111a05e7c1cd8129aa346c68800000002097015a03248606099,
    0x2c68888b1045634444438148e84626438e15438d421f213a6085a0eeb542c468871cacc41c443e4570851a21ccac4198ca0eea29a0149d6e42ac68800000080197015a0324860a099,
    0x1634444c8829b1a2222c411d8d11110e0559a228c84f4d634446427a6b1a223443d158d111a05e80414625589bc6c68800000002097015a0324c606079,
    0x2c688899105563444458824b1a22221c0b39414e141c5daa608ca0ee94b503850717aa321c443a254e02e221e8ac6118ca0ee83030e4acb1b2ac68800000080197015a0324c60a079,
    0x88564c4c3f34ad030b41f9ac6888c84f5d634446817a3a5c09c443c0580b51941e00096888989b46c68800000002097018202a4c6080b9,
    0x2c68888b105acab026217d2a5381c08b9c589831a21f100545aca91b46c68800000002097018202a4c60a079,
    0x2c68888b105cec21331080faa321c40ba5588b11a21df8094525c6d286c68800000002097018202a4c786079,
    0x221593130fd12b40c2d07e82ea810663e933444ca11ec00b03a99a9c46c68800000002097018202a50608099,
    0x2c68888b105f634446427b4b1a22340bd2589831a21f080b0325ca9c46c6880000000209701820304060a079,
    0x2c68888b10616344444382b95a061683ef54e10e045e4c614688d89b46c68800000002097018203050606079,
    0x442b26261fa6568185a0fcb2a60c2d07b4a8c61c08bd2d2e04e221df00b0325ca9c46c68800000002097018203240608099,
    0xb1a2222c418a22c6d1120b5d84266210368b9432847d6aa321c40ba6d88b11a21dfc42900e9a9b32c6880000000209701820324c58a079,
    0x58d1111620cac68888870592b40c2d07ddb13063443e1d4e02e029e4c089026d89bc6c6880000000209701820324c606079,
    0x88564c4c3f0d4630e029ece568185a0fcf634446817a6a5c09c443c0d80b51941df409688d285b2ac6880000000209701820324c608039,
    0xec213501811aa16232838a55190e221d18273006c57266c68800000002097018222c40787079
  ]

set_option maxRecDepth 4096 in
private def certRLRLRRR : BTree :=
  .leaf [
    0x88564c09bf258d111909ebc65100ccb5466c68800000002097018222c50587079,
    0x222c6d1120bdd8426a1103c8b9432847d48a8661683b755190e221d3043a00d1a9b32c6880000000209701822324458a079,
    0x86ac05470785d1104cc81781334b0a3b7d81171941e7058c50896d286c688000000020970182a2a4c686059,
    0xb1a2222c41bbb084cc41f70ba222989032a50c95037ddae10a340b9dd60c51a05cdc570508991266c688000000020970182a2a4c6860b9,
    0x2c68888b1070a50597027df52864a81bef52988e109cf4094325cad286c688000000020970182a2a4c786079,
    0x58d1111620e6568185a1032ac2c31117b381a34c683b6d89911941f1c0b05a8989b46c688000000020970182a2a4c788059,
    0x254c185310712a60c29882e2e88916240e3b0a0c445f90094325cad286c688000000020970182a2a50686099,
    0x58d1111620ea568185a102ee50515037b4a5a11c21389d89911941f2c31b306d8a346c688000000020970182a3040788059,
    0x16344444383495a0616840ea94165461f9e568885a101d542c4688717a8c61c053d3584351a21dd0115c09d29c46c688000000020970182a30445880b9,
    0x1634444438335282ca8c3f34ad030b42042568885a10356340c6887a3aa16234438c584351a21dd420ea1096e2a6c688000000020970182a30446860b9,
    0x4a9830a620d94a0b2a30fc32b4442d081b8a864c683b5584351a21dc8615e09ca5a32c688000000020970182a304468a039,
    0x4a9830a620d6568185a103ca50595187e5aa16234438cd84351a21dcc409d05a85a32c688000000020970182a3044788039,
    0x9530614c41d58d11110e0d6568185a10425d1128c8810b13223283e458d111a21e94416c08969c46c688000000020970182a3050588059,
    0x9530614c41dca9830a620c4aa1c65090652b4442d082076141888bfb570851a05ce403426d1aa42ec688000000020970182a324068a099,
    0x9532214c41cd8d11110e0d8ba14519103b2b4442d0813a5a11c4438d58d111a21e980b05ac989b46c688000000020970182a324c588059,
    0x16344445883b05395a80c1ca94169c21fb94a196a10ff0e508b5087b6a5311c443a0529c0e109cec416a0d189b32c688000000020970182a324c58a079,
    0x16344445883c21395a2241d294169c21fb5ca116a10f6ea50cb5087f7ae10a34439e560c51909ccc53020d1a9c36c688000000020970182a324c68a039,
    0x2c68888b107a0b5632a083a761099883f34ad110b42089ca116a10f6b4b42385071ca8c0dc283d452d40e221c62c08b8ca0f3a2d3280999122ec688000000801970182a324c68a059
  ]

private def certRLRLRR : BTree := .node 18 certRLRLRRL certRLRLRRR

private def certRLRLR : BTree := .node 36 certRLRLRL certRLRLRR

private def certRLRL : BTree := .node 71 certRLRLL certRLRLR

set_option maxRecDepth 4096 in
private def certRLRRLLL : BTree :=
  .leaf [
    0xb1a2226442058d111909ed595604e10fab035494e076bb1a223213d3d89831a05f18050325ab5c46c68800000002097018a12c4068a099,
    0xb1a22264420d8d111a21ee2c6888c84f6d542c4611716aa321c08ba9588b11a21e0c408325ab5a86c68800000002097018a12c40787099,
    0x58d11132210a21593026fd52a60c6887b82ea81310bea588b11a21e08408325ab5a86c68800000002097018a12c50587099,
    0xb1a22264421d8d11110e0fa56818d02ff05d5026607d566889a303d954e10e205e50508325a91aa6c68800000002097018a12c50686099,
    0x2c688899108888b1b444840b1a223443dcd8d111941edd17286818fb3542c461171baa321c08ba9d88b11a05e1005b025aae446c68800000002097018a1324458a099,
    0x1634444c8845b1a22221c1fca9831a21ed656818d02fef634446507a8b13063443e2d4e02e109e5005b025a8ed46c68800000002097018a13244686099,
    0x58d11132211e54c18991084a50598137e076141c443f052988e045ce8088325aaea86c68800000002097018ab2c40787099,
    0x9530626442382d58606a0ee54c18991082ec2838887ea2e889310c13529c0e029ce4109d11a35a86c68800000002097018ab2c50587099,
    0x2c68889910916344444384695306260c2215438d086115d8507110ff32b444681828a5311c2839f529c0e109cf0054325aae446c68800000002097018ab324458a099,
    0xc4e86a10ec8ab80c45870f0ec46141b87a2e50d405f66b3107110fb29d304283774aa321c40bb24aca11161dd010116eaaa42ec6880000000209701aa0324068a099,
    0xd6846142f11634446887b64688ca623e64ac230a61df00b0525c6d286c6880000000209701d202a48786099,
    0x6b4232a078bb1a22221c24876230b09c3ec6888d10f6f598838818198e84626438dcac230a61e0404506e9aa42ec6880000000209701d20324858a099,
    0xb1a2222c42632254538211cbaa070a0e565d0a46507cd2ea123283e54ac231941fa256818ca0ff02e031a6c51b46c6880000008019701d314050608099,
    0x7418a1683a33a2150b09d18417065cb1266c688000000020971509b2a50706059,
    0x7418a1683a558ca11909f6dd10a8990ea5634446427daae045c053e2d7102e045f0c21602caa9b32c688000000020971509b324070a059,
    0x2521a8c84f2d2961460a796b10663053cb589831909e58044571a57172c688000000020971511c2c40707079,
    0x12829c6507bb9486a3213cbca9831909e0e54c88ca0ef5634446507bfb086a3213c1589831909e60044571a57172c688000000020971511c2c4070a079,
    0x1d2147102f84e94238117c2ae045c08be157102e205f080d01acab3266c688000000020971511c2c40787079
  ]

set_option maxRecDepth 4096 in
private def certRLRRLLR : BTree :=
  .leaf [
    0x74c42321394562231829ca00b0465db1266c688000000020971511c2c50587079,
    0x9414e3283dd4a0a71909f0254c88ca0ef3602d4642779b1a223283e058d111909ee8054571a54972c688000000020971511c2c50706079,
    0x3a0c51a21d31d10a8ca0e98e888c650735acc4234439ad68c11941d32b5088d10e9826202b1131baac688000000801971511c2c50707079,
    0x74851c443e23a508e141f19d3108c84e575850c64272bae045c283e357102e221f1021602caa9b32c688000000020971511c324458a079,
    0x4a4351941e65d0628d02e9b2961465079b7442a340ba9ba1431a05cdab3108d02e6d620cc65079bad182340ba9d89831941e66b5088d02e9a2aa202caa9b32c688000000801971511c324470a079,
    0x9414e340bde4a4351941e6a54c18c22f092829c60a7c195322340bbdd80b51909deec6888d10f83610d4650784b1306308bcd58d111909ef00781a8b72a86c688000000020971511e2e447060b9,
    0x953061683f1588331941e4840dd0a9913a6c68800000002097155a02a48606099,
    0xa981a119831ae109c40bdeca0a70a61f6c4ad8089913a6c68800000002097155a02a486060b9,
    0x58d11190a042c6888d10fdb634446427d2a9c21c443a4584351941dfc07686896a446c68800000002097155a02a486090b9,
    0x163444642811953061683f5ca9910b41f4c4182cd1b6346c68800000002097155a02a4860a099,
    0x54e02e205d1844d806a913a6c68800000002097155a02a50606079,
    0x163444642812b1a223213e9d4e10e221d246b3008ca9b46c68800000002097155a02a50609079,
    0x15c2838117e454c0d08cc15d88b11a21e480b0325cb1266c68800000002097155a02a50706079,
    0xb1a2232140758d111909f7254c885a0fab5380b88874ea6341c40bbed8d111a21ef8096888989b46c68800000002097155a02e406090b9,
    0x2c6888c8501f2a60c2d07df953221683ebd31a0e205df009b025caa346c68800000002097155a02e4060a099,
    0x2c6888c84fbb2a6442d07d4a8c6232838954e02e205d1c44d806a913a6c68800000002097155a02e50606099,
    0x334449c0604254c885a0fad4a703850713a9c05c443a858d111a21ef404d886a85336c68800000002097155a02e50609039,
    0x2c6888c8502b634446427dfa9c05c443a7d8d111a05f0808d826caa346c68800000002097155a03240609079
  ]

private def certRLRRLL : BTree := .node 18 certRLRRLLL certRLRRLLR

set_option maxRecDepth 4096 in
private def certRLRRLRL : BTree :=
  .leaf [
    0x2c6888c8502ca981a119842a9c05c443a655190e109e584aa00caa9b32c68800000002097155a0324060a079,
    0xae141c08bfb570a0e109fed5303463107d634446427e0aa321c213cc588b11a21e544aa00caa9b32c68800000002097155a0324070a079,
    0x254c185a0fc7634446427dea8c6232838ad4e10e221d1c60de129aa346c68800000002097155a03248606099,
    0x58d11190a04ec6888d10fdd634446427c7a9c21c443a5d84351941df808d88ad85336c68800000002097155a03248609039,
    0x58d11190a05153034233088c19520637b1ae109c443e04a0a70a61f680a816caaa42ec68800000002097155a0324860a039,
    0x8e845c40bdb4a9830b41fb254c185a0fc0539434607d6acc4234439cd7084e221efec4198ca0f2a2ba0148d6e42ac68800000080197155a0324860a099,
    0x19a220cc5031634446427e282a64c0d3edd8ca11a21eec044351d57172c68800000002097155a22c40707079,
    0x58d111942072c6888c85031634446427e3b1a223283ea58d111a05f0c044351d57172c68800000002097155a22c4070a079,
    0x16344465081db1a223443f7d8d111909f86c6888ca0fab518c4681717a9c21c40ba7584351a21e102b2805c509aec68800000002097155a22c487060b9,
    0x334441a8605ec6888d10fe10354962276fb10663443cbd88331a21e582b2805c509aec68800000002097155a22c48707039,
    0xcd1116a0819b1a223443f8aa6069c220c943582e20fab5988468873bae109c443df588331a21e66c4198d10f3019a2c0d2263aac68800000080197155a22c487070b9,
    0xb1a2232840f58d11190a05ec6888d10fe5634446507d6b1a223213e4584351a05e08552805c50976c68800000002097155a22c4870a039,
    0x50d60889be9c42b24351da465300cab1566c68800000002097155a22c50587079,
    0x58d11194207ec6888c84fcb634446507d7b1a223213e4d4e10e205d3c054351d54972c68800000002097155a22c50706079,
    0x33444998207153034e11060a1ac17107d7a5a81c2839ed4e02e221d2ac6508d10f743034631535b8ac68800000080197155a22c50707079,
    0x2c6888ca10352a60c4c87edb1a223213f358d111a21f62a3188d02e314c683888780a9c05c40ba458d111a21f042b2805c489aec68800000002097155a22e447060b9,
    0x16344465081bb1a2232140cca9831321fbac6888d10fb34a70388171aa6341c443c0d8d111a05efc2143a5c48972c68800000002097155a22e4470a039,
    0xcd11270181db1a223283f3ca9911321f66215931a0ed5027498c276da9c05c443a5d8d111a05f00214391d48972c68800000002097155a22e50707039
  ]

set_option maxRecDepth 4096 in
private def certRLRRLRR : BTree :=
  .leaf [
    0x45432e141feec6888ca0fd4e98835017d6885651623b655190e141e5c4aa00caa9b32c68800000002097155a2324458a079,
    0xb1a22328411d8d111941faec6888c84fd1634446427cab1a223443e254e02e205d24216305d48972c68800000002097155a23244706079,
    0x2c6888ca104963444642820b1a223283f62a6069c2210dd3106a02fb34b503881740aa321c283ccd4e02e221d36c6508d02f782aa210cd49b32c68800000080197155a2324470a079,
    0x163444642821953062643f958d111941fa6a3188d10e33634446427cba9c21c443a8584351a05e0c2143a5c48972c68800000002097155a23248707039,
    0x58d11194208a3a117102f6f634446887f354c0d384422ba620d405f6294e070a0e395988468173cae109c40be0d88331a21e6ec4198d10f341a20c0ed4a336c68800000080197155a2324870a059,
    0x19a220cc504b634446427f482a64c0d3ed58c231a21ee8552005ab5466c68800000002097156212c40687099,
    0x58d11194209ac6888c8504b634446427f52d5813843ebd8d111909f14552005ab5466c68800000002097156212c4068a099,
    0x58d11194209ec6888c84feecd5026607d7b1a223213e654e10e205d44552005ab5466c68800000002097156212c50686099,
    0x33444998209a54c18d02feccd5026607d4a5a81c2839d54e02e141d4ac6118d10f762542305ab5466c68800000080197156212c50687099,
    0x2b8507110ff35c2838507fcb1a223443fe58d111941fe4b5604c88fb15988464273faa321c08bcd588b11a05e680ac2253ae446c6880000000209715621324458a099,
    0xb1a22328414ca9831a21fd6c6888c84ff1634446427cdb1a223283e354e02e109d440a8325aaa466c68800000002097156213244686099,
    0x2c6888ca105563444642828b1a223283fd4a9831a05fe4a7286a10fb34b50388173eaa321c283cdd4e02e221d4ec6118d10f78308c22538ed46c6880000008019715621324468a099,
    0x58d111a220fac6888c85056d1b00662772a5381c08b89d4e10e141d08094888d89b46c68800000002097158202a50609079,
    0xb1a2234441fd8d11190a0b111630d42f8f634446817c7a9c05c283a2d89831a21e78510525c6ac46c68800000002097158203240609079,
    0x2c6888d110816344465082fb1a22321416962a91a05ea1956070a0eef4a70385071ab1a22340be4589831a05e88504351957172c68800000002097158222c4070a079,
    0x58d111a22106c6888c8505c58aa34607a4aa161c283d255190e221e785d080cc57266c68800000002097158222c40787079,
    0xb1a22344421286b08171c9c510325cb5266c68800000002097158222c50587079,
    0xb1a22344421d8d1119420c0a15c2d08f9b2a6444c87ad813a4c4c3b6d4e10e109d14214391e54972c68800000002097158222c50706079
  ]

private def certRLRRLR : BTree := .node 18 certRLRRLRL certRLRRLRR

private def certRLRRL : BTree := .node 36 certRLRRLL certRLRRLR

set_option maxRecDepth 4096 in
private def certRLRRRLL : BTree :=
  .leaf [
    0xb1a2234442258d1119420c553037102edecab0328477aaa161c443d3d5190e221e8421610cd49b32c6880000000209715822324458a079,
    0x163444688845b1a223284194a9831321ec5c14a4c88e2d634446887cbb13063443d0d4e02e109d08216305d48972c68800000002097158223244706079,
    0x50ae02d482b505648713f1282b24389f900b0625d91266c688000000020971582a2a50686099,
    0x16ac2a07076a981b0a17b474c419503eec09d2620ddb808c526c6d286c688000000020971582a2a50706079,
    0x58d11190a0d5414b29c0fd32a64429880fb1a223443e4d89911941e9019850a989b46c688000000020971582a2a50708059,
    0x21395c2141d28296ca81fee54c1853102ce98832a07f02858d988417d7084e205f2002866e9aa42ec688000000020971582a324068a099,
    0x58d11190a0d9414b29c0fd12a60c298811a5a11c2139c58d111a21f286b060cd89b46c688000000020971582a3240708059,
    0x1634446888460539598141caa606ca81ed654c18531028e98832a07e7a5311c2138bd29c0e221c6c214a0cd89b32c688000000020971582a324070a079,
    0x10d5822660f0b1540d4304a50b1851984464550270bd8d81171a21de4109d11956466c688000000020971582c2c40687099,
    0x58d11190a0dcb1542d4101ee98838887eeae109c40be3d60c51a21cb8415c09d31266c688000000020971582c2c406870b9,
    0x2c6888d1108f634446428382c551330408d2988e045c5469420d636266c688000000020971582c2c40787079,
    0x16344465083ab1a2232141ccad03130610254c18d0304f2a64468882964551a80bd9589911a21ea0116b11951386c688000000020971582c2c40788099,
    0x12a60c68884774c41c40bef529c0e029c50211519c35466c688000000020971582c2c50587079,
    0x9530634441d4ad03132211654c88d1104b2b4444c183eb13223443d3d8d111a05f30054325d51386c688000000020971582c2c50588099,
    0x12a60c68183850564c683f1d60c51909c9c0ac690d6d232c688000000020971582c2c50687039,
    0x21ab0c4c41d942b853820f9415931a0fd8a0ac98d07eaa8c0e32838b409d25461db2c08b8d10ef42141d11955466c688000000801971582c2c50687099,
    0x9532234441ccad03132210e54c18d1104d2b4444c183f81334a8c3b5d8d111a05f3410ab1194ab86c688000000020971582c3244588099,
    0xb1a2234442458d1119420ed53037102f6ce98838817e9a5311c2838cd29c0e109c5842850e949b32c688000000020971582c324458a079
  ]

set_option maxRecDepth 4096 in
private def certRLRRRLR : BTree :=
  .leaf [
    0xb1a2232841e4a9831a060ed53037110f70a0aca8c17f2ae109c443e5d60c51909ca8508c0cd49c36c688000000020971582c324468a039,
    0x58d1119420f65688898308d2a60c68882a74c09c40bfe3a620e221fcca1636a030815181c68871ca8c0e34438dd66211a05cfec08b8d10ef628ad02556e446c688000000801971582c324468a099,
    0x1d84288b0eab542c28c1832b1a223443edca5851161e483b0808c6d286c6880000000209715d202a487060b9,
    0xd4c460c4f13634446887f6aa161460c184a1950a61e4c061d26c8d2a6c6880000000209715d202a48786099,
    0x353119503c8072a2ca11c4231516508e2f634446887f9aa161460c21ca1950a61e5004116cdaa42ec6880000000209715d20324858a099,
    0xec214458759b1a22321424a22c6e109f22a858518308b634446817e094b0a22c3cad8d111a21f6844500e9aa33ac6880000000209715d20324870a039,
    0xb1a2232842598ab04351ca0084548d95b46c6880000000209715d2f4450588059,
    0x3b084d18212204e92e20fee42ae16147c9883a4b883f2942b85851f300ac291aa898ec6880000000209715d2f4450706059,
    0xcd11068c825a9c05380bffca8331161df006c226c913a6c6880000000209715fa02a48606099,
    0x19a222d0901f5380a7017fead421a843ffba428c285f140645ca9913a6c6880000000209715fa02a486060b9,
    0x16a50818deaac6888d0301d53842708802b1306264401ca4351161e500a45a996a446c6880000000209715fa02a486090b9,
    0xa72808c6f9f63444688825b1a22340c07d898313220180c620d1b6346c6880000000209715fa02a4860a099,
    0x1d84288b0ea9546428c1806b19423443ed4a8331161df80a43a9991266c6880000000209715fa02a487060b9,
    0xd4c460c4f0a8d1194c483eaa321460c01ca8331161df40b4325c91266c6880000000209715fa02a48786099,
    0x110ac911a7e066889322408d6a10d421ff406c226a913a6c6880000000209715fa02a50606079,
    0x1598835087de6688930641356a10d421ff806c226a913a6c6880000000209715fa02a50606099,
    0xa8e80538f9d6344468883e6688932240858d031a220140a0da8c89b46c6880000000209715fa02a50609079,
    0xa981b06275588564b813f54a1170a61ef40b4325c91266c6880000000209715fa02a50706079
  ]

private def certRLRRRL : BTree := .node 18 certRLRRRLL certRLRRRLR

set_option maxRecDepth 4096 in
private def certRLRRRRL : BTree :=
  .leaf [
    0x4a9830a61e16c6888d0302153842708805b1a22340bfeca0b50a61e540a0da8c89b46c6880000000209715fa02e406090b9,
    0x254c18530f1363444688826b1a22340c08d89831321ff80b4425c6a546c6880000000209715fa02e4060a099,
    0x2568188b0f1118a8911a7b4b1a22344413d4e109c2200006c226a913a6c6880000000209715fa02e50606099,
    0x2c6888d0305763444681812a9c21384404ca0b50a61e4846e806a85336c6880000000209715fa02e50609039,
    0x4a9830a61e1ac6888d1107f63444681813b1a0634440158d111a05ff80c3525c8ab46c6880000000209715fa03240609079,
    0x35a118313c5222c6c286116a8587102f6d63444681814ad421a84401d89831321ffc05110cda9b32c6880000000209715fa0324060a079,
    0x353119113c6d6620d421fa6c6888d110511d08b8427b6ad421a8440358d111a05ffc04116cdaa42ec6880000000209715fa0324060a099,
    0x54c0d9503ae58d111a06125116371110811d08b8427b5ae205c40c00ca1170a61ef805110cda9b32c6880000000209715fa0324070a079,
    0x353119503c714e50d111f42b3106a02fcd5c2838887fcaa321460c054a8331161e0004116cdaa42ec6880000000209715fa0324858a099,
    0x4ad031161e1ea3186a10f6763444688829b1306264400d8d111a060006670129aa346c6880000000209715fa03248606099,
    0x58d111a060b2c6888d0302b6344468880db13062644024a4351161e4c26d006c91336c6880000000209715fa03248609039,
    0x4458d850c19550b0e221ee2c6888d0302d5a843508804ad421a84403ba428c189f0c04116cdaa42ec6880000000209715fa0324860a039,
    0x6a6232a078f29ca1a303e8d6620d421f86c6888d110551d08b8887b8ad421a8440456a10d422006541988b0f022e14148d6e42ac6880000008019715fa0324860a099,
    0x7610a22c3aba22c6e2060b6b8507102ff75c40b88880b9506622c3bfd8ca11a21f6c0411ccdaa33ac6880000000209715fa0324870a039,
    0x1d8428982eab150c981a7ddaa3214643ff3a0c51321d480a43a9991266c6880000000209715fa12c407070b9,
    0xd4c46222f135c2838887e08a864c0d3ef55190a321ff40a750f191266c6880000000209715fa12c40787099,
    0x6354142375facc41a80beed70a0e221fa80d4325d91266c6880000000209715fa12c50587099,
    0x110ac97107e4ae141c443f23a0c50b09d180c2bc6c51a36c6880000000209715fa12c50707039
  ]

set_option maxRecDepth 4096 in
private def certRLRRRRR : BTree :=
  .leaf [
    0x353119883c818d51110dd9eb3106a02fcf5c2838887f98a865c283fc57102e22200c0c296ca8ac2ec6880000000209715fa1324458a099,
    0x7610a2643aca22c6e2060be2a1970a0fef5c2838887f6ae205c444023a0c50b09d280b01acc49b32c6880000000209715fa1324470a039,
    0x899a216a12511631133088cd110662817aa3214643ffca1171a21efc022b91a57172c6880000000209715fa22c40707079,
    0x7610a3053ae56620d421fb99a222c450335380a708801ae205c40bffba0c51941d4c225811d5718ec6880000000209715fa22c407070b9,
    0x95306340bc5989d06261d8ac6888d1108163444688819b1a22340c0bd8d111a06004022b91a57172c6880000000209715fa22c4070a079,
    0xd6847014f1163444688841aa161c443da57102e205ff8082325d52a66c6880000000209715fa22c40787079,
    0xb8a84446f53598835017dcaa321464400ba428e221f1869880ca52d66c6880000000209715fa22c485870b9,
    0x12b40c68178e2e2a13303d5c42b25c09f9ac6888d110356344468880aa9c05380c02ca4351a21e680a1da5a5098ec6880000000209715fa22c487060b9,
    0x222c622660c59a220d43031546428c8807950663443c14a4351a05e58096305a50976c6880000000209715fa22c48707039,
    0xa981b8507572e2a13303d656620d421fb59a222d41037546428c8808a9c053844034a4351a21e6e54198d10f061d1540d1263aac6880000008019715fa22c487070b9,
    0x5616232838658d111a060b6c6888d1103763444681818b1a22344405ca4351a05e5c096305a50976c6880000000209715fa22c4870a039,
    0x2c6888d0305c8d1184e182baa3214644023a428e109f080d3506c6d232c6880000000209715fa22c48787039,
    0x6274109c760b1a22344421442b2444df7c082225ab1566c6880000000209715fa22c50587079,
    0x95a06340bc8189d06261d86c6888d1108710ac97027e86688933040ed8d111a060080a2b91a54972c6880000000209715fa22c50706079,
    0x442b25c41f8e21592e20fc4cd11262181ca9c053844023a0c51829d300bab11a5097ac6880000000209715fa22c50707039,
    0x54c0dc283ac989d06261d8e21592e20fd910ac97107eb6688933040f54e029c2200e508b8d10f802901531539b8ac6880000008019715fa22c50707079,
    0xac21b85075a54c0dc213ab442b25c09f9ec6888d1103b63444688803a9c05380c014a0a71a05ef00a1da5a5098ec6880000000209715fa22e447060b9,
    0x5610dc283add8d111a060bec6888d1103d6344468181cb1a223444024a0a71a05eec0b03a5c48972c6880000000209715fa22e4470a039
  ]

private def certRLRRRR : BTree := .node 18 certRLRRRRL certRLRRRRR

private def certRLRRR : BTree := .node 36 certRLRRRL certRLRRRR

private def certRLRR : BTree := .node 72 certRLRRL certRLRRR

private def certRLR : BTree := .node 143 certRLRL certRLRR

private def certRL : BTree := .node 287 certRLL certRLR

set_option maxRecDepth 4096 in
private def certRRLLLLL : BTree :=
  .leaf [
    0x54c0dc283ac442b25c41f96c6888d030616344468181fa9c21384406ca0a71a05ee80a1db1a5098ec6880000000209715fa22e50707039,
    0x35a11c283c5989d0ca11d92c6888d1108910aca3037eeaa161c443dad7102e2220180b610ca49b32c6880000000209715fa2324458a079,
    0x12a60c68878a95a06340bc6d8d111a2211621592e04fd363444688821b1a2234440358d111a060140b6305a48972c6880000000209715fa23244706079,
    0x1d8428ca0ebb10aca7017f2acc41a80bf847422e141edec6888d030415380a70880bb1a22344403ba0c51909d340d2908c6ea32c6880000000209715fa2324470a039,
    0x4a9831a21e3153037110eba62743888766acc41a843f9d6620d405fcac6888d11045542c38887b7b1a2234440456a10d40602a508b8d10f822d1610ca49b32c6880000008019715fa2324470a079,
    0x74c42344397c42b28c61fb6c6888d03063150cb8817fbaa321464405ba428e109f100b416ca4a42ec6880000000209715fa2324860a039,
    0x12b40c68878f88564b883f0d8d111a060cac6888d030476260c4c880bb1a22344404ca4351a05e60096305a48976c6880000000209715fa23248707039,
    0x3b0851a05d7958588d10e1b598835087f1acc41a80bf7d8d111a22092a8587110f736344468880cad421a80c05ca4351a21e6654198d10f081c1610ca4a336c6880000008019715fa2324870a059,
    0x40d8c84e42133444e221d1c080c6cd95266c6880000000209715fa53e50587079,
    0x14b8827017df62989c053a8d4e109c060000831a5d95266c6880000000209715fa53e50587099,
    0x39484a02dd6a97104e10ff0c531280b74e5488d310c21d4e029c22008025851aaa98ec6880000000209715fa544407070b9,
    0x40ab25c41fd697104e10fe8c531380a74f5488d310c1854e109c220340b7051a6899ac6880000000209715fa54450707039,
    0x66c09c443ac151d06261da297104e10ff54b8827087f566889c443a5d8ca11a21f96c6888d1100429011915a5b8ac6880000008019715fa54450707079,
    0x39484a02dd5a97104e10fd0c531280b748950663283fcd4e109c22014091825a5542ec6880000000209715fa740406090b9,
    0x52e209c21fae97104e10fc4c531380a749950663283fb54e109c22024091825a5542ec6880000000209715fa74050609039,
    0x66c09c443ad951d05a81d9697104e10fd94b8827087e366889c443a858ca11a21fdec6818d1100a290428ac71d2ac6880000008019715fa74050609079,
    0x8d0e050b8316688834640c4a8331161dd8470508d6d286c6880000000209715faa2a48706059
  ]

set_option maxRecDepth 4096 in
private def certRRLLLLR : BTree :=
  .leaf [
    0x3b0851161ce158588434e275c2138817ed66888b4240dd84351a21e443ac408c31266c6880000000209715faa2a487060b9,
    0x158588434e256260c4c8832b1a2234440c5899113220ac46c505596346c6880000000209715faa2a4870a059,
    0xa50597027695616210d38a454166309fac081d25d91266c6880000000209715faa2a48786099,
    0x158588434e2b6340c68881cb13062644185899113220b00c2b25d8a346c6880000000209715faa2a48789059,
    0x1530360c4f486b50322271205ab0a81c1db344499120780a1c25cb1266c6880000000209715faa2a50706079,
    0x54c0d9503d3870aa8b11ec446a98d10ed563444688846ae109c40bf0d50b0e205edc0a0aaca89b32c6880000000209715faa324070a079,
    0x2a630c189e96c6818d0306b6340c68881fb1306264417d8d111a220544c450e98a346c6880000000209715faa3248589059,
    0x5282d3843b6294331a21db9ca117110ede4272b88183aae109c443f947422e205ee04b420ca8a52ec6880000000209715faa324858a099,
    0x17428d421ec2c6888d0306d6260c4c882db1a0634440958d111a2208c0a34c8cad266c6880000000209715faa3248706059,
    0x5282d3843b5a94331a21db414e565090735c2138887efaa161c40bdc9684a8b11eb40d4a0ca8a336c6880000000209715faa324870a039,
    0x1c2aa3187b25616222c38d02d58d1820e6b8427110fe28d0e350882db1a22344412570a0e221fee541988b0eee2c00a6ca8a52ec6880000008019715faa324870a059,
    0x711a8c61ed55858444701d4a8c27087b595066109c0a4a833084e04c4a240992d266c6880000000209715faf48487070b9,
    0x332a302702102aca7087fb95066109c0856604d421fec562d1116a346c6880000000209715faf484870a059,
    0x56161111c094a833084e04807a84a972346c6880000000209715faf4848789059,
    0xba8488b0ff06b50221c7dc81564b883fc2a446c151ecc0a2599c2d266c6880000000209715faf4850707079,
    0x14a43284702ca52194238158a82cc09c0b45416604e0540b506d132266c6880000000209715faf4c40787099,
    0x5290ca7040dab0b08b8205c332a298902ec42aa7087b760d8916240dd4606d405edc0ba085468d4ec6880000000209715faf4c4858a099,
    0x14a4329c1044a52194e08215616117040d45416634206aa8c85191045546428c8821950661684114a8330b42086c4c189910341bd40c6a7098ac6880000008019715faf4c487070b9
  ]

private def certRRLLLL : BTree := .node 17 certRRLLLLL certRRLLLLR

set_option maxRecDepth 4096 in
private def certRRLLLRL : BTree :=
  .leaf [
    0x5290ca7040cab0b08b8206486a545890334a8c27017b92c2b0a6240cd4606d405ee4562d05468952c6880000000209715faf4c4870a039,
    0xb8ac2d081d0cca8c6840ec54166342076a8c85191049546428c88239506616840ed89831322092c4c18991046260e8a548894ec6880000008019715faf4c4870a059,
    0x29486538206017152989030ac2c22e081e8a82cc68410322a88b120780c2bad48894ec6880000000209715faf4c48786099,
    0x14a4329c1038ac2c22e081c21a94a6240e161588b120700a356d488972c6880000000209715faf4c48789039,
    0x29486538207d585845c103f150598d081faa32146440fca8330b4207ec4c1899103e26ac049c9494ec6880000008019715faf4c48789059,
    0xaac488b0f702274850b7dd468723283dc40ab20c4df740829a5d89466c6880000000209715faf4c50587099,
    0x5d42045c7f472908b1141747414606a0b06a11054ae266c6880000000209715faf4e40787079,
    0x28cd4630fee1995260c80fa5461380bda2a446e045ed808686cd89466c6880000000209715faf4e485870b9,
    0x519a9c21f9558584cc104a19952644825a5c41380bf2ca83319420a008e825d8942ec6880000000209715faf4e485890b9,
    0x1995161481140d8d846415d6604d405fd8662e1296a346c6880000000209715faf4e4858a059,
    0x1466a7087e7561613304152b0b099820a59a142e20fcf4b8827087e7950663284154a83319420a6214b2e20fce29680b152e42ac6880000008019715faf4e486090b9,
    0x2ea1028cbf256604d405f900da8c6c8d266c6880000000209715faf4e48786059,
    0x1ca422d41060ac2c266082621394b424181615899120980b5825c89332c6880000000209715faf4e48789039,
    0x394845a820bd58584cc104e427296a082f40d8e344417ca833194209ec6818d1105e15cc025aaa42ec6880000008019715faf4e48789059,
    0x1466c2987f535a8140cbefc0ab20c4df780a606caa9466c6880000000209715faf4e50587079,
    0x28cd8d10fc6ec28346084208caca6242152e209c05f8c0b5825a89332c6880000000209715faf4e50589079,
    0x2c6888d03096227494e0735ae221c40c2158d111a06108544098c55bc6c6880000000209715fb04450606079,
    0x2ea10a623f31ad408b81f99085d4588fcd4b8827017fc501aca703f356604d421ff02a250cc55b46c6880000000209715fb04a4070a079
  ]

set_option maxRecDepth 4096 in
private def certRRLLLRR : BTree :=
  .leaf [
    0x151d318505a1195c2d082d8e828c61416cac230b420b404686cc52266c6880000000209715fb04a40789079,
    0x1d85066210626b5020e17e2a5c41380bf54ac230b420c80c2186c55b46c6880000000209715fb04a50589079,
    0x175091305fa044e92d40fdb4b8827017f9501aca703f0a22b85a120f8042186c4daa6c6880000000209715fb04a50706079,
    0x2ea122643f4889d25a81fb99a148d10fdd4b8827087faae221c44420a80d65381fa6c6818d1107e2e8406cd95266c6880000008019715fb04a50707079,
    0x2ea10a703f784656133210d9a142d40fde81b1868c84395846264421d8d031a2210c262906c4e546c6880000000209715fb04e44589079,
    0x5d4214e07f12ea10a703f80465713221019a142d40fe2cd0a16a07f040d8e3444204ac231322102c6818d110802606848d8dc46c6880000008019715fb04e44789079,
    0xba848982fd66b5028c87eba5c413843f056604d405f800c2186c4dd46c6880000000209715fb04e50606079,
    0x1466c6887f235a814643f63b0a0d406111085d8990fe54b8827087ecae221c40c224ac231306116c6818d0308a2a02186c4dd46c6880000008019715fb04e50609079,
    0x2ea122643f9975091305fccd6a05190fe66b5028c17f3668523443f9b34291a05fce97104e10fe74b8827017f374889c443f9ba444e205fceb3026a10fe7598135017f312a11905d56346c6880000200819715fb04e50789079,
    0x10363313108e819598d084795846205bc4cad03110de246a1905d91266c6880000000209715fb93e50707079,
    0x4458c44cc24222562346120ba140d18f1a5d42065478d958463283c6cad031a21e34115c51aaa972c6880000000209715fb94440707079,
    0xd7108c84e096344468884bb1942328425d8d111a2212840556cab5466c6880000000209715fb94450587079,
    0x5d883888705b1a2234442658ca1194213295182a310965d0a46887902ea123283c84ac231941e4256818d10f20280a991525b8ac6880000008019715fb94450707079,
    0xa2264b42426d62229886136a6210e1509b6260c65084db1a21c44426b2589901a304860a02a,
    0x163443444878b1a21a84429d8d10d18214ac688711109e0a14452c2d95634400000001037589901a324c60803a,
    0xb1a21a3043cc3531106617ec6886a110ab63443444854b1a21c4442858d10d11213ac688888709a2c2034cb2ae96344000000010375a9d09b324c68605a,
    0x2b80a65090ad63443460856ae02a260c2758d111a2213ac4c18ca109a0177445d731563440000000103c589901a304860a03a,
    0x58d10d1821eec68868890f563443888858b1a21a8442bd8d10d112146c688888709e2029b46d473963440000000103c5a9d09b2a5068905a
  ]

private def certRRLLLR : BTree := .node 18 certRRLLLRL certRRLLLRR

private def certRRLLL : BTree := .node 35 certRRLLLL certRRLLLR

set_option maxRecDepth 4096 in
private def certRRLLRLL : BTree :=
  .leaf [
    0x2c68868890f92a64231884e95a04a7042758982e14213ac6888d1109c01796a5d721563440000000103c6c9901a304860a03a,
    0x2c68868890fb2a64231884f95304a70427d8d111a2213ec68170a109e08484b642d9563440000000103c6c9901a305060803a,
    0x16344350885b35c4088d44139422216a146870a70850a21101c71d532363440000000103c6cad29f304458a07a,
    0xb1a21a8442e54e10d182166c68868890b219024aac6b3363440000000103c6cad29f305058707a,
    0x6ac06344427d4e10d42216ac68868c10b4ac6440d185972a06328427d4e11194213ec6888d1109e0c01baab44cd63440000000103c6cb5320305060803a,
    0x16344344487eb1a21a8442f58d10d182176c6888d110a20a1435642f15634400000001041589901a324c60803a,
    0x16344344487f94168a8c42ed8d10d18217ec6818ca10a208882b642d956344000000010416c9901a305060803a,
    0xb1a21a30440d8d10d112201d2a089910f3282d44c185e95a05a80c2758983190a15ac6888d110a0089434a464eb6344000000010416ca109b305068605a,
    0x163443460862b1a21a22430395021c2a13ea7088d030f01902c46571336344000000010416cad29f30485870ba,
    0x72941384431d8d10d18218ec68868890c218461aac6b336344000000010416cad29f305058707a,
    0x163443460883b1a21a224413a5406342142505a4e030a2ec08a70884ead18234442758d111a22142c6818d030a22850168b2ae96344000000010416cb109b305068605a,
    0xbaa0119512f19a846508ce95a04b88432ab1901c4625698d08d030a80aa0471635956344000000010416cc162030406080ba,
    0x5d50385089981aa5460c34d8d10d422191a3606a0319cac64468889695a06340c35d11a3194215ea7018c850f6211426ca52536344000000010416cc962130446860ba,
    0x2c6886889109282994e085676045070c27580b4e14215ab80a710309c029366ad2e1563440000000104176ad01a2e5060903a,
    0x19a8488170f16344350886bb1a21a30432b9422c152146870a8ca10f602b0325366a963440000000104176ad4202a5060907a,
    0x19a1450170fd63443508869b1a21a30433b9502214e13ea7088ca10f622a1968b86c563440000000104176b13202a4c6080ba,
    0x314a8e10a1fac6886a110d563443460868b1a21a2243354e1119421eac6888d110a222a1968b86c563440000000104176b1320324c60803a,
    0x4a982438a1b558c8063512a01ac354c8ea363440000000104176c151f2c4c5880ba
  ]

set_option maxRecDepth 4096 in
private def certRRLLRLR : BTree :=
  .leaf [
    0x70529a10c68394a0846620288d18ca10bc02a8175c8ea363440000000104176c151f2c5058907a,
    0x15303054714c10c1c70b56a363440000000104176c151f324458907a,
    0x58d10d1821bac68868890d810829a5d4e2363440000000104176c151f324c58805a,
    0xa505a7088a55610ca8c455d8d10d1121b6a7088c230f40841c75344d963440000000104176c1620324c60607a,
    0x2c688688910f63443508872b1a21a30437b94a0a10e1fe870a8ca10f608a1a6abb21563440000000104176c55a02a5060907a,
    0x58d10d112216c68868c10e118a8c2d08d072941464440d2e051a221e6c05a70a10ac08a1a6ab321563440000000104176c55a02e5060903a,
    0x163443444886b1a21a84439d8d10d1821c6870a8ca10f408a1a6ab321563440000000104176c55a0324060907a,
    0xaa1c51911912a60b310875b1a21a2243a2b1910b4225aa7018d030f0018c348dae2363440000000104176c95a02e4c6060ba,
    0x58d10d182226c688688911163443508876b1a21a2243aab1911a2224ea7088d030f6018826cdaa3363440000000104176c96212c4c6860ba,
    0x550b0a1621dd9a224cc11116344350887735a11a84464ab1911a22252a7018ca10f3620cb8888551511446cc89336344000000400c176c96212c4c6870ba,
    0xb1a21a224454a434546217ec6888d110a820ac246d7215634400000001046589901a304860a03a,
    0x2c68868c11196344344488bb1a22221c2ed8d111a2215ec68888870a40a14375544c7634400000001046589919b2a4c78805a,
    0x58d10d182236b80a85071155c0544c8879b1a22221c2b58d111a22156b1118c1509a0a103b1444bb634400000001046589919b304878605a,
    0x2c68868c111f6344344488eb1a22221c2f58d111a22162c68888870a60230b6adca1763440000000104658a109b2a4c68a05a,
    0xb1a21a224484a0b4546217ac6888d110a823012a5d72156344000000010466c9901a304860a03a,
    0x58d10d18224ec68868891256344444385f95306260c27d8d031a22162c6888c850a40285b35558c76344000000010466c9919b304078805a,
    0x58d10d182252c6886889122e95035088799532198142756222e02a13ac6888d110aa2a04331454bd6344000000010466c9919b304878605a,
    0x58d10d18225ac688688912b282d44c185d95322161427d8d031a2215ec6888c850a608a1b4ad32176344000000010466ca109b304068a05a
  ]

private def certRRLLRL : BTree := .node 18 certRRLLRLL certRRLLRLR

set_option maxRecDepth 4096 in
private def certRRLLRRL : BTree :=
  .leaf [
    0xb1a21a2244bca9908c6214ec6888d110a608742a9b32156344000000010466cad01a304860a03a,
    0x58d10d182266c68868891312a60b5088579532198142a58434e10a146c6888d030a40a01bb1544b96344000000010466cad19b304878605a,
    0x1ca118c230cc1081971e52a36344000000010466cad29f304458a07a,
    0x158c822350b204c83465b1336344000000010466cad29f30485870ba,
    0xa9c22221c31d8d11110e186c68888870b202a4337254b96344000000010466cad2a3304078707a,
    0x16344344489a728463284351ae20846620a870a8c850bc02a4335a54b96344000000010466cad2a3304478607a,
    0x2a70888870c563444443860b1a2226442d54e111a2214ec6888d110a40a02bb2a44b96344000000010466cad2a3304878703a,
    0x2c6886a111392a64266089bb1a21a2244dba540e22214254c170a10b12a643842855ad182340c2858d111942156c6818c850b0026662d44ceb6344000000010466cb119c304478607a,
    0x66c42305431b94a1190a18ec68888870b80880baab5b436344000000010466cb532030406080ba,
    0x16344344489d7284634443458d11110e16e870a8c150ba08c0baab52636344000000010466cb532030486060ba,
    0x117288d111209d3028c88ce9530517043398ab0c18a262a7088c230a60a0c3b6244b96344000000010466cc1523304478607a,
    0xb1a21a2244f4a9908c6214ac6818d110a404a6a2a58d9563440000000104676ad01a2e4c60a03a,
    0x2c68868c1143634434448a09484e260c29ca990d406152c21a71110b00225bb1558b963440000000104676ad19b2a4878905a,
    0x58d10d18228ac688688913f2829c4c185695321a8442ad80b4e222156c6888d030ac0225bb1558b963440000000104676ad19b2e4078905a,
    0x19b0284350c1634444588656a91191144e9ae208c6220a870a8d110b008a1355aa4b963440000000104676ad2a32a4478907a,
    0xb1a21a844524a982998228ec68868891472829c65085795305c2842bd8434e10a15ec6888c850ae08d034d2a4d963440000000104676b119c2c4c78607a,
    0xa9c22205c3358d11110e19958c831a10b208a1c6b3a4c563440000000104676b13202a4c6080ba,
    0xa9c2222c43554e11110e1a6c68888b10d163444443867b1a2232842d54e111a06162c6888d030ae08a134ea84c763440000000104676b13232c4c78803a
  ]

set_option maxRecDepth 4096 in
private def certRRLLRRR : BTree :=
  .leaf [
    0x19b0285850c5634444c886b6a91188544d58d11190a16e870a8ca10ae018434a6cab363440000000104676b53202a486090ba,
    0xb1a2226443a4a990438a182a7018c230a618a2948c8da363440000000104676c151f2c4c58a07a,
    0x1634434448a595a0518c439aa606ca82298c55868c1130022c3a6254b963440000000104676c15232a4478907a,
    0xb1a21a2245358d11110e1b254c141c30cc08c1355a84cb63440000000104676c15232a4c78805a,
    0x2c688688914f634444c8875b1a22221c36ca990634218aa7088ca10ae0d802715a4b563440000000104676c16202a4c60a07a,
    0x58d10d1822a6c6886889151634444c88765610da84455ca982a32219ea7088c850b008c1351ac4cb63440000000104676c16232c4c78607a,
    0x8c54604cc3658d11110e1ba335085310c620c3345396c363440000000104676c16a02a4c6080ba,
    0x58d10d1822aa215989830e363444458871b1a22221c379ae209c2226e870a8d030b0204196abd51963440000000104676c55a32c4078907a,
    0x88566264437d4630a10e1c2c68888b10e12b40a8c186f35c4138444e52e051a22156c05a71030aa044416ab991b63440000000104676c55a32e4478903a,
    0x58d10d1822b2c688688915763444458873b1a22221c39462a313221a2870a8d030ae0188265dae2363440000000104676c56a12c406890ba,
    0x2c688688915a20a1265eb215634400000001046809901a304860a03a,
    0x1634434608afb1a21a2245758d11190a17ec6818c850bc08a1b55544c7634400000001046809919b2a4c78805a,
    0xb1a21a84459d898299822c6c6886889162ea22464287974a81c2843cd6222e10a1e6b80a8ca10f20882b4d4c4bb634400000001046809d19c2c4c78607a,
    0x58d10d4222d2c68868c1165634434448b07503234443dba142e2221eeb31071110f75c21468887b14a103ad2a4b96344000000400c6809d19c2c4c78707a,
    0x1634434608b6b1a21a2245aca0b50b0a176c6818c850ba0185bcadca1763440000000104680a109b2a4c68a05a,
    0x10619d1e52a363440000000104680ad29f304458a07a,
    0x2c6888d110cc18d82a65713363440000000104680ad29f30485870ba,
    0x1634434448b8b1a22344433d8d11190a182a708711111e0883353244d763440000000104680ad2a32a4878709a
  ]

private def certRRLLRR : BTree := .node 18 certRRLLRRL certRRLLRRR

private def certRRLLR : BTree := .node 36 certRRLLRL certRRLLRR

private def certRRLL : BTree := .node 71 certRRLLL certRRLLR

set_option maxRecDepth 4096 in
private def certRRLRLLL : BTree :=
  .leaf [
    0x58d10d1122e6c6888c850c208b0355a44e963440000000104680ad2a32a4c78707a,
    0xb1a21a2245bb5488d086276870a708511c08a2355aa4b963440000000104680ad2a3304478607a,
    0x1538438428bdb1a2234443454e10e22223ac6888d110ba06243b2a54b963440000000104680ad2a3304878703a,
    0x58d10d1122e9ca1188170cc08a3475364a963440000000104680ad3a02a4c60a07a,
    0x2c68868c1179634434448bbb1a22321432b942311621aa870a708511e08a2355aa4b963440000000104680ad3a32c4c78607a,
    0x1634434448bdb1a22344434d8d11190a18aa7087111118018435168a9763440000000104680ad4202a4860a09a,
    0x58d10d1122fac6888c850c620a43553bb1963440000000104680ad4202a4c60a07a,
    0x1538438428b8b1a2234443554e10e22222ec6888d110bc08b435132a9963440000000104680ad420304860a03a,
    0x58d10d112301ca5088870c620a2b2ae89c363440000000104680b53202a4c6080ba,
    0xb1a21a2245fb5488d42226a870a7015116204432ab525363440000000104680b532030486060ba,
    0x2c68868c1185634434448c1b1a22321435b942311621a2870a70851180284329daa3363440000000104680b53a12c4c6860ba,
    0x7294198846654e02e04623a88d18ca111c1a801a8d8da363440000000104680c151f2c4c58a07a,
    0x58d1119421b6a70870231161580170b562363440000000104680c151f304458a07a,
    0x1634434448c5b1a22344437b54c0ca1233e870a711111e2520346a54c763440000000104680c15232a4c78805a,
    0x294e070150e8e0a516228d072941988467511a3194223ea70170231160ea0359aa4e963440000000104680c15232c4c78607a,
    0x1634434448c4b1a22344438d8d11190a1b2870a711111c30303a5a54cd63440000000104680c1523304078805a,
    0x1634434448c35610d988455aa606c28629aa708702311c0ea035a2a4b963440000000104680c1523304478607a,
    0x1634434448c7b1a22344439354c0ca1232e870a711111802d03255a9c363440000000104680c16a02a4c6080ba
  ]

set_option maxRecDepth 4096 in
private def certRRLRLLR : BTree :=
  .leaf [
    0x1634434448c6b1a22344439d8d11190a1ba870a71111162c40325356c363440000000104680c16a030406080ba,
    0x1634434448c8b1a2234443aa74c0991232aa708711111822a0168b722363440000000104680c55a02a4860a09a,
    0x210d699822a2c68868891936344468887695a05460c39a74c0998233aa708710311e2c40168b715363440000000104680c55a32c4878609a,
    0x813a626443940d52d4061d654c14e110eb2b40a8c1872b1a22344432511a31a22232a70171031182540168b954363440000000104680c55a32e4478609a,
    0x346c0983226a1a9885a11301006172356a363440000000104680d529f2e4458a09a,
    0x394a1132218ec6818d030cc1022b36c893363440000000104680d529f2e4c5870ba,
    0x2c6886889196ac60c05a84fa9c21c4444b58d031a221a6c6888d030c0042c346a54c763440000000104680d52a32e4078709a,
    0x2c68868891942b88b222851b1305c44435c66a0e10a2021a9885a113208ac356244c763440000000104680d52a32e4478609a,
    0x2a708708519f53843888895b1a0634443558d111a06186c6888d110be08a2352244bb63440000000104680d52a32e4c78703a,
    0x2c68868891982c6516a08518cd40c0d43fb942313221a298d08d111360874275484a763440000000104680d53a02e4c6060ba,
    0xb5280d4319ed1b0266089d86a6226444db9423132219a505a31310bc08744794a4a763440000000104680d53a02e4c60a03a,
    0x1634434608ceb1a21a224669ae20e142142335070a11036260b881865a634234444e3942313061a9d2a071030f208b0351a44bb63440000000104680d53a32e4c78703a,
    0x2c688688919eac64409984fa9c21c44449d8d031a2219ec6888d030c40882b5152a1763440000000104680d54202e4060a09a,
    0x2a708708519753843888892b1a0634443458d111a0618e505a85310ba08d03b15299d63440000000104680d54202e4c60a03a,
    0x2c6818d110c223401a9d722363440000000104680e951f304858a05a,
    0xcd1134448c572942205c2fd8d111a221bec6888d110ca2120356a54c763440000000104680e95232a4c78805a,
    0xcd1132848c85632108cc2958d111a221d6c6888d110d21d06231466b563440000000104680e95a02a4860a09a,
    0x1634434448d0b1a22340c36d8d111a221aa521345c10a81d06231466b563440000000104680e95a0304860a03a
  ]

private def certRRLRLL : BTree := .node 18 certRRLRLLL certRRLRLLR

set_option maxRecDepth 4096 in
private def certRRLRLRL : BTree :=
  .leaf [
    0xcd1134448c71632a20cc2ed8d111a221cac6888d110d606303295a9c363440000000104680e96a02a4c6080ba,
    0x66889c2146358d111a221cdaa4468191342220335559c363440000000104680e96a030406080ba,
    0x4458e221c64d50b113062a6508b2d410a822201753715363440000000104680e98a02a4878609a,
    0xb1a2226444758d11116222ec6888d110f41510352c2d9563440000000104b589901a324c60803a,
    0x2c688899111f6344445888cb1a22221c3f58d111a221eec68888870f00d0832aa8dc363440000000104b589901e2a4c6080ba,
    0xb1a2222c448d8d1113222021a9831070be0b182a5d721563440000000104b6c9901a304860a03a,
    0xb1a2226444ad8d11116224ac6818ca10f410811b642d9563440000000104b6c9901a305060803a,
    0x58d11132225ac68888b11276344444387fb1a22221c3ed8d0319421eec6888c850f00d1034aaadc363440000000104b6c9901e30406080ba,
    0x58d111162252c6888887121634444c8881b1a22221c3e56223184615ac6888d110f2290434aa723363440000000104b6c9901e30486060ba,
    0x58d11116226254c885a112a14023ab5319563440000000104b6cad01a304860a03a,
    0x58d111162266c688888712f2a6442d089695322068c485843518461fac6888d030f00d01346a723363440000000104b6cad01e30486060ba,
    0xb1a2226444ed8d11110e269aa2111330f42880971e52a363440000000104b6cad29f304458a07a,
    0x1634444c889bb1a22221c414a9911a0624a1a9830350be2841c6b32a9963440000000104b6cb109b304068a05a,
    0x254c88d111372a64468189895322340c48d68c11a22152c6818d030f42841c68b2ae963440000000104b6cb109b305068605a,
    0x1634444c889c95322340c4cd8d11116220e54c88d111272a644681894ad182340c2ad8d1119421e6c6818d030f60d01a66b522363440000000104b6cb109e30446860ba,
    0x4a0a70a6228254c885a112410a2b2a58d9563440000000104b76ad01a2e4c60a03a,
    0xb1a2222c44fca9910b42246b4607111114109016ad2e1563440000000104b76ad01a2e5060903a,
    0x58d111162282c21a8ca111c10c23aad319563440000000104b76ad01a324860903a
  ]

set_option maxRecDepth 4096 in
private def certRRLRLRR : BTree :=
  .leaf [
    0x1634444588a1b086a30544bca9910b42242c21a8ca111e08413a6a723363440000000104b76ad01e2a486090ba,
    0x2c68888b1145634444438849532216844a568c0e222236b80a8c850ac08c3346296b363440000000104b76ad01e2e406090ba,
    0x2505385311436344444389e95322168449d80b5194222ac6818d110f008413a628dd363440000000104b76ad01e2e4c6060ba,
    0xb1a22264451d8435190a26254c88d0312a044c16ad44b963440000000104b76b109b2a4c68a05a,
    0x12a60c6888a3b086a321450584351a0622ec6888c850f4044c16ad44b963440000000104b76b109b324c68605a,
    0x58d111322292c21a8c85143610d46508999532234444b584351a06232c6888c850f608d42663895363440000000104b76b109e2c4c6860ba,
    0x9530604cc682b190846633ec05a8c151140ca0354c8da363440000000104b76c151f2c4c5880ba,
    0x2c55202d46415438226632254c881331960d80348d8da363440000000104b76c151f2c4c58a07a,
    0x28570429c6397429034631e54c881331940882ea8d8da363440000000104b76c151f2c5058907a,
    0x58d11110e294ba1441c318c0580971e562363440000000104b76c151f324458907a,
    0x462a2428e1b2c688888714c30809b1d4e2363440000000104b76c151f324c58805a,
    0x1634444588a8b1a22264444294161c2a29654c88d1119e15801715a4b563440000000104b76c16202a4c60a07a,
    0x1634444588a9b1a22221c53d8d111322226a7088c230a22041975344d963440000000104b76c1620324c60607a,
    0x5662119421dd116368c1153542c38888775282d384454ab1909c22336a7018ca10a1620cc68888d148662d5e6a996344000000400cb76c1620324c60a07a,
    0x1634444c88ab88564a70438d8d11110e21a54c8899119802a196abb21563440000000104b76c55a02a5060907a,
    0x2a31870a10e16344444388595322264466d2e051a2213ab460711111a02a196a3329563440000000104b76c55a02e406090ba,
    0x2215929c10df18a8951886d2e852344462ca991132233ab4607111114284196ab321b63440000000104b76c55a02e5060903a,
    0x1634444c88acb1a2222c45558d11110e21e870a70a109e02a1c6ab321563440000000104b76c55a0324060907a
  ]

private def certRRLRLR : BTree := .node 18 certRRLRLRL certRRLRLRR

private def certRRLRL : BTree := .node 36 certRRLRLL certRRLRLR

set_option maxRecDepth 4096 in
private def certRRLRRLL : BTree :=
  .leaf [
    0xe98840998537610a20cc2f562231a0619eb8118d030ca08a435a2ce5363440000000104b76d501e2a4c6860ba,
    0x25053853115c05c8346d721563440000000104b809901a304860a03a,
    0x58d1113222d6c68888b115c04a835642d9563440000000104b809901a324c60803a,
    0x1634444c88b6b1a2222c457d8d11190a1fec6818c150fc284432aa8dc363440000000104b809901e2a4c6080ba,
    0x12829c2988afb1a22221c56d8983182a242c4c18c15114284432aa723363440000000104b809901e30486060ba,
    0x2c688899116010d416a464ab63440000000104b809d09b2a4c68605a,
    0xb1a22264458d8d11190a202b80a8c150a810a296a4a4a763440000000104b809d09b2a4c68a05a,
    0x16260c6888b19486a340c5758983190a246b111710311410d416a464ab63440000000104b809d09b324c68605a,
    0x2c6888991164e90a35088bb7602a264434bb0231a221aeb31071111195c2146508570cc02a664691b6344000000400cb809d09b324c68a05a,
    0x58d1113222ce521a8d0315f6260c642894b1a22328440d8983190a236b80a8ca10aa056422e3895363440000000104b809d09e2c4c6860ba,
    0x2c6888991168e90a35088c17602a264433bb0231a22196b310711111f5c2146508580eb04236389536344000000400cb809d09e2c4c6870ba,
    0x9486a14c44058d111a2220ab80a8d030a80588352d2d9563440000000104b80ad01a2e4c60a03a,
    0x9486a14c440ca43502661fec6888c8510963444688883ad18234442b570151a22156c6818d110fc054433a28dd363440000000104b80ad01e2e4c6060ba,
    0x58d1113222fec688888716e04b4971e52a363440000000104b80ad29f304458a07a,
    0x1634444588bdb1a22221c5c33428d4061faa70871030fc08b4346252b363440000000104b80ad29f324858709a,
    0xb1a2226446058d1111622fac688888717220a2a3ac693363440000000104b80ad29f324c58707a,
    0xb1a22264460d8d1111622edaa210d190f401b6465366a963440000000104b80ad3a02a4c60a07a,
    0x2c6888991185634444588bcb1a22221c5d33508e02a1e2870a70150f001b6465366a963440000000104b80ad3a0324c60607a
  ]

set_option maxRecDepth 4096 in
private def certRRLRRLR : BTree :=
  .leaf [
    0x2a318701510b6344468888566888b50442531a0e14215ab4608c230ac03a3225c8ea363440000000104b80c151f2c4c5880ba,
    0x58d11110e30d4a0b0a3314a30741b1e562363440000000104b80c151f304458a07a,
    0xb1a2222c46358d11110e312c6888d1110c03a2225c4ea363440000000104b80c151f305058805a,
    0x1634444588c7b1a22221c62d8d111a2221e870a71030f004a2326c4da363440000000104b80c151f324c58805a,
    0xb1a2222c464d8d111a222213a600d1912202a096ab722363440000000104b80c55a02a4860a09a,
    0x1086b8ca1151634444438c8b1a22344444974289c2231aa70871110fc02a096ab722363440000000104b80c55a0324860609a,
    0xb1a22221c65332a0a10e18a1a982a310a430189b254da363440000000104b80d529f2e4458a09a,
    0x1634444588cfb1a22221c65d4e10e2061fd9a226a110fc03609bac893363440000000104b80d529f2e5058709a,
    0x58d111162334b5282d4119e9d84071184ea5c09460c42435309c22156c6888d111021074175484a763440000000104b80d53a02e4c6060ba,
    0x58d11116233ac6888887198cca8285886082a6538442c354421c2a1eac6888d111001074175484a763440000000104b80d53a02e4c60a03a,
    0x2354951886b32868889c2ec0d5254621a61a982a070a410123b152d9563440000000104b80d55a02e4060a09a,
    0xb16228391086c61222388466888b8844252e04a322212521a80a710818ac234c893363440000000104b80d579f2e4c5870ba,
    0x28149726695363440000000104b80d57a22a5068605a,
    0x54c0d031c62d4630a306316c21a898312e0522232c4da363440000000104b80e951f30445880ba,
    0x95306168454ab190c44617ec6888d1111006a21b1464b563440000000104b80e95a02a4860a09a,
    0x1584365410e5634444438d0a8c61464463b14a89c061fac21a89911321506331466b563440000000104b80e95a030486060ba,
    0x5610d031c63d4630a30631e521380a713c0242330c56b363440000000104b80e979f30485870ba,
    0x2b086818e3194a0b09c314a031ac35d51a363440000000104b80e979f304858a05a
  ]

private def certRRLRRL : BTree := .node 18 certRRLRRLL certRRLRRLR

set_option maxRecDepth 4096 in
private def certRRLRRRL : BTree :=
  .leaf [
    0x12a60c65088956321c08c3fd8d111a22220aa1c0a1719005149693722363440000000104b80e98a02a4860a09a,
    0x35a11330452a344653122aec0ca8d1114002809753715363440000000104b80e98a02a4878609a,
    0xd6844cc115288b1b4448c90ec45c40c32d50b0d4061dac0ca8d1114205149693722363440000000104b80e98a0324858a09a,
    0xaa161a84436b2a88988626a52838991146020c9715ad4363440000000104b80e98a12c4078709a,
    0x153036a030eaab80b88186baa161a8443ad5190e2221aec458898314806a09694762363440000000104b80e98a1324458a09a,
    0xb1a0632145ad8d11190a24ac6818c8511c10a1c75544c763440000000104b8a9911b2a5070805a,
    0xb1a2232145758d03190a256c6888c851161021c75558c763440000000104b8a9911b324070805a,
    0x58d0319422dac6888c8515f6340c642896b1a22328449d8d03194223ec6888c851180380a31ba95363440000000104b8a9911e2c407080ba,
    0x4a9910b42262c6818d1111604b414a42d9563440000000104b8aad01a2e5060903a,
    0x2521a85310ff6344464289e9532216844cd8d031a22232c6888d031142041326296b363440000000104b8aad01e2e406090ba,
    0x1290d46818809414e340c5058d111a2226eb80a708511410a1971558b963440000000104b8aad11b2e4070a05a,
    0x16344464289f9532226444dc21d4626217ec6818d0311c06b8475444e763440000000104b8aad11b2e5070605a,
    0x9486a344440ca0a71a22286c6888c851456344468889cb016a340c3cd8d111a22236c6818d0311e03c2a25b954363440000000104b8aad11e2e447060ba,
    0x2c6888ca117404609b1e52a363440000000104b8aad29f324458907a,
    0xb1a2232845dd8d11190a2dec6888c8513410b0175a44b963440000000104b8aad2a22a4470a07a,
    0xb1a2232845e33604a066182870a70850a610b0175a44b963440000000104b8aad2a2324470607a,
    0xb1a22344460d8d11190a2fec6888c8513a028096a6cab363440000000104b8ab13202a4860a09a,
    0xb1a2234446133604a30618a870a70150a4084446ab525363440000000104b8ab1320324860609a
  ]

set_option maxRecDepth 4096 in
private def certRRLRRRR : BTree :=
  .leaf [
    0xb1a2234446458d11194229ea70870230ba0580971e562363440000000104b8ac151f324458907a,
    0x1634446888c9b1a22321461d8d1119422a11728111712010ac176244b963440000000104b8ac15222a4470a07a,
    0xb1a22321462442b262621c518e80ca913a10d8475a44cb63440000000104b8ac15222a5070805a,
    0x1634446428c5b1a2234445558d11190a29a870a71110a61520466a54c763440000000104b8ac1522324070805a,
    0x8435c4c88a8b1a22328454d8d11190a296a70870230bc10ac176244b963440000000104b8ac1522324470607a,
    0xb1a2232146358d111a222ad33600d431240aa046538ac363440000000104b8ac16202a5060809a,
    0x1634446428c7b1a22344456462a262621b2870a71110a40858465356c363440000000104b8ac1620324060809a,
    0x2d4a084e467c35306342246c6888d11120050623254da363440000000104b8ad529f2e445890ba,
    0xb1a2232846658d111a222761a9831a112430c09b254da363440000000104b8ad529f2e4458a09a,
    0x2c6888ca119a9ca0865484e88565421c2b435306342252c6888d1112810ac176244c763440000000104b8ad52a22e447060ba,
    0x58d11194233ac6888c85194cab0388887886a60c68449d8d111a0626ac6888d1112210b0175a44b963440000000104b8ad52a22e4470a03a,
    0x5632191143054e10e222182c6888d1112e0582a30d4da363440000000104b8ad551f2e445890ba,
    0x2a70871110c234c0236c4da363440000000104b8ad551f2e5058905a,
    0x6a98038544aab182d08619ac6888d111341520466a54b963440000000104b8ad55222e4070a05a,
    0x158c168c10d262ac1622891654a146443fd4e10e22218ac6888d111321480175a44c763440000000104b8ad55222e447060ba,
    0x9d30071188056305a3043522e50232a242c6888d11130100e976244b963440000000104b8ad55222e4470a03a,
    0x31560b11449231d01c46276a70871110c61016475a44e963440000000104b8ad55222e5070605a,
    0x2e2a1384440ab182d42219cc5582e05128ca9428c188186a60c6844a54e02e20619ec6888d111380422a66550a763440000000104b8ad55a22e447060ba
  ]

private def certRRLRRR : BTree := .node 18 certRRLRRRL certRRLRRRR

private def certRRLRR : BTree := .node 36 certRRLRRL certRRLRRR

private def certRRLR : BTree := .node 72 certRRLRL certRRLRR

private def certRRL : BTree := .node 143 certRRLL certRRLR

set_option maxRecDepth 4096 in
private def certRRRLLLL : BTree :=
  .leaf [
    0x294325c4219446a92e050d6ac60b50886845ca0c6144b43530634224ec6888d03136282c266558b963440000000104b8ad55a22e4470a03a,
    0x3a888c28623ab811710318202283a76519b63440000000104b8ae901a324870a03a,
    0x3a888c28622eb811710317602053372d1d363440000000104b8ae901e2a487060ba,
    0x5632191143154e02e22218ac6888d1113c1d40428b722363440000000104b8ae951f2c485890ba,
    0x4a991086a26a315121470da0408956e8da363440000000104b8ae951f2c5058809a,
    0x2a3186a030d806189b254da363440000000104b8ae951f324458809a,
    0x2a70171110c6031ac35d522363440000000104b8ae951f324858905a,
    0x15438d42229ac458899115a16203a62519b63440000000104b8ae951f324870a05a,
    0xa981a6608c531560b50448d4630d4221bec6888d111420515169a84c763440000000104b8ae95222a447080ba,
    0x2c6508d1115c14a0176244d763440000000104b8ae95222a4870605a,
    0x2b086e1421b958c168c10cc050d16aaa4b963440000000104b8ae95222a4870a05a,
    0x6809b2b694363440000000104b8ae95222a4878605a,
    0x54c0d33046218ab05a8224a215931310e2051946aa84c763440000000104b8ae95222a5070805a,
    0x25681883310a62ac16a0894a8c61a84438531a0a322212c6888d111442920469a94c763440000000104b8ae95222c407080ba,
    0x25681883310e62ac16a089388564c4c437942b81c4631ec6888d1113e0515469a84c763440000000104b8ae95222c5070803a,
    0x6688a321462d8d111a222a99b0250870c01120476a54c763440000000104b8ae9522324070805a,
    0x12b40c419886a8c61a84438d8d111a06296c6888d111401120475a54c763440000000104b8ae9522324470803a,
    0x3a620d086262215940b90da0621ba62529763440000000104b8ae9522324858a05a
  ]

set_option maxRecDepth 4096 in
private def certRRRLLLR : BTree :=
  .leaf [
    0x58d111a0629aa70171110c21580172a44c763440000000104b8ae9522324870605a,
    0xe50528c887374c41a3044dd2d409c222ad8b0a51910d5632846888af0d0383a62519b6344000000400cb8ae9522324870a05a,
    0x1634446428d05632198843054e10e22219ec21a89911420516151464b563440000000104b8ae95a02a486090ba,
    0xcd1146818c8b1a22340c53d4e10e2221a2c21a899114002621b1444bb63440000000104b8ae95a0324860903a,
    0x1584371110e4ac60b508869a8c61a80c3954e10e2061a6c6888d1114804a116a284d763440000000104b8ae95a22c487060ba,
    0xcd1106a18c92c550270c64d883313222c6c6508d11160040d16a284bb63440000000104b8ae95a22c4870703a,
    0x1d8428d110eaa1ac1710899acc4226443ac54866342266c6508d11165632846888b1118741aa284d76344000000400cb8ae95a22c487070ba,
    0x1584371110e72a60c4c18a956305a8443558d111a062a2c6888d03146040d16a284bb63440000000104b8ae95a22c4870a03a,
    0x7610a34443bbb0851a061d9d3106a03139598844c8877acc42260c3b57084e206272c6508d11169632846818b3158342a6369196344000000400cb8ae95a2324870a05a,
    0x2c6508d1116a04809795aa3363440000000104b8ae96202a4860609a,
    0x39414630a1b0b95050330c6060c9695b23363440000000104b8ae96202a4860a09a,
    0x1a988988629a50ca8ca115c05809713a9c363440000000104b8ae96202a4878609a,
    0x668893224634a9911942276c6888d1115605a096938ac363440000000104b8ae96202a5060809a,
    0x6688a321463d8d111a222b19b0250870c40210975559c363440000000104b8ae9620324060809a,
    0x6a6226608aa0e545421c33c62a2a10e1be50ca8ca115e0308951c76a363440000000104b8ae9620324858a09a,
    0xe50528c88710e54542c434462a2a1621c58b0a51910d1632846888b60c828455d72236344000000400cb8ae9620324860a09a,
    0x11a34189c6857102e2062425283899116206a0969489d363440000000104b8ae96212c4078709a,
    0x1d84289910e0ea843881894acc42260c3857102e222252c45889831660308955c762363440000000104b8ae9621324458a09a
  ]

private def certRRRLLL : BTree := .node 18 certRRRLLLL certRRRLLLR

set_option maxRecDepth 4096 in
private def certRRRLLRL : BTree :=
  .leaf [
    0x2c6888d1115a0506a32c4da363440000000104b8afd29f2e445890ba,
    0x2c4c1898317e06c09b2c4da363440000000104b8afd29f324458907a,
    0x56620d4062818a544c4318205a1b28a521763440000000104b8afd29f324458a09a,
    0x2c6888d1118005a096a252b363440000000104b8afd29f324858709a,
    0xb1a22340c6558983132230a98d0518313c05b0169a44b963440000000104b8afd2a22a4470a07a,
    0xb1a22340c65d4e109c222dac6818d0317a05c246aa44b963440000000104b8afd2a22a5070707a,
    0x2e214b11467d2e049c0627e50538ca115e05cc16a2a4c763440000000104b8afd2a22e447060ba,
    0xb1306260c5d58d111a062de50538ca115c0582971a44b963440000000104b8afd2a22e4470a03a,
    0xb1a06340c67d4e029c222bec6888d03170012246aa54b963440000000104b8afd2a2324070707a,
    0xb1306260c6658983132230621592e0514005b0169a44b963440000000104b8afd2a2324470607a,
    0x110aca7088a3ad421a80c58314a898862edd062684317606d4230b711b63440000000104b8afd2a2324470a03a,
    0xa8c568c119c627426608cead421a8445a56620d42228eb8427111143632846888a1168b0328a4d996344000000400cb8afd2a2324470a07a,
    0xa9c0538445758d111a062e6c6888d1115c04a216a244bb63440000000104b8afd2a2324870703a,
    0x2c4c1898319b634446888cda5c09380c51531a0a32228ac6888d11166040e16a2a4d763440000000104b8afd3222c487060ba,
    0x2c6888d1119d6260c4c18bc8a82cc68450d8d111a062eec6888d0316205cc16a2a4c763440000000104b8afd3222c4870a03a,
    0x7610a340c32394a0e206192b5086a11165598835018a4aa321464459531a0a306292c6888d11165632846818a416894230b69196344000000400cb8afd322324870a05a,
    0xa9c0538445ad8d111a062fac6888d1116a05b846933a9963440000000104b8afd3a0324860903a,
    0x5c54222387fa9c0538445ed31a0a32227e521a84270fe23202a65732363440000000104b8afd51f2c485890ba
  ]

set_option maxRecDepth 4096 in
private def certRRRLLRR : BTree :=
  .leaf [
    0x14e5011722762a0b31a11402e203475722363440000000104b8afd51f2c4858a09a,
    0xb1a2234446854e109c222e2521384271200516a30c4da363440000000104b8afd51f2e445890ba,
    0x254c180b514c051897ab522363440000000104b8afd51f2e4458a09a,
    0x2a7084e1117235c0232c4da363440000000104b8afd51f2e5058905a,
    0x6688a32846458d111a22322c6888d1117a06189b2c4da363440000000104b8afd51f324458907a,
    0x35a1102e444306548332222b842711113e0506b2a24d9963440000000104b8afd51f324458a07a,
    0x58d111a222fac6888d1117426203a6551a363440000000104b8afd51f324858905a,
    0x54e029c222eaa8c8519116022a03366519b63440000000104b8afd51f324858a05a,
    0x9530622c454a74c01952202c6888d11192050e96a244b963440000000104b8afd5222a4470a07a,
    0x354c01a32256c6888d11176050e16aa44b963440000000104b8afd5222a4870a05a,
    0x12a60c4588a711aa4b50435c0d525a821d698d0519113c050d17a2b8b963440000000104b8afd5222c4070a07a,
    0x4ad031162214b8a84cc1103518c3508885a634146445154e029c222e2521a8ca11020516969a84c763440000000104b8afd5222c487060ba,
    0xa50c96a0865a538138443a454166342286521a8ca1100040f16aa84bb63440000000104b8afd5222c4870a03a,
    0x2b086e0461bac6888d1116e068c172a54b963440000000104b8afd5222e4070a05a,
    0x1584370a10e4a981a6218c5a8c61a84443d4e109c222f652138ca112c0516969a84c763440000000104b8afd5222e447060ba,
    0x5610dc28439d8d111a0630e52138ca112a050f16a2a4b963440000000104b8afd5222e4470a03a,
    0x54c0d310c6258d111a06312a7084e1117c051a469aa4e963440000000104b8afd5222e5070605a,
    0xe505280b873a5a81464439d4e029c222ed8a544c1917604a42363691b63440000000104b8afd522324070a05a
  ]

private def certRRRLLR : BTree := .node 18 certRRRLLRL certRRRLLRR

private def certRRRLL : BTree := .node 36 certRRRLLL certRRRLLR

set_option maxRecDepth 4096 in
private def certRRRLRLL : BTree :=
  .leaf [
    0x254c188b11512b40c458886421ae26445454630d42221ac6888d11170050e96a244b963440000000104b8afd522324470607a,
    0x3b08519421dcaa1c68c11509d304650881a538138443bd6620d4222a2b8427111145620cc688881168a432a24d996344000000400cb8afd522324470a07a,
    0xcd1146818c5b1a22340c62d8d111a222f2c6888d111722ca016a244d763440000000104b8afd522324870605a,
    0x1ca0a51910e4d5304688896a5a8146443955190a3222caa7014e111796308c6888960e0a432a2519b6344000000400cb8afd522324870a05a,
    0x354c01a3224ac6888d1118214801755aa3363440000000104b8afd6202a4860a09a,
    0x39414620e1b2c6888d0317e020c9755523363440000000104b8afd6202e4060a09a,
    0x66889380c6358d111a0631aa7084e1118016c0175589c363440000000104b8afd6202e5060609a,
    0xe505280b871a5a81464438d4e029c223058a544c191820308951c76a363440000000104b8afd620324060a09a,
    0xcd1146818c7b1a22340c63d8d111a2230ac6888d031802a204653525363440000000104b8afd620324860609a,
    0x1ca0a51910ded5304688893a5a81464437d5190a3222d2a7014e111856308c6888930e828445d72236344000000400cb8afd620324860a09a,
    0x2a7084e0315c1c602a654e2363440000000104b8afd79f2e5058905a,
    0x54e029c062d6c4c1899116e26803a7551a363440000000104b8afd79f324858905a,
    0x65581460c4bd29c09c061d2c4c18991178010e468a54b963440000000104b8afd7a22a4870a05a,
    0x2a8c8519116e0638436b694363440000000104b8afd7a22a4878605a,
    0x5610d310c6358d111a2230ec4c18991174010e474a54b963440000000104b8afd7a22e4070a05a,
    0x2a606e0461b2a7084e0316a356046aa84c763440000000104b8afd7a22e5070605a,
    0x22e50c152262a8c851911760505b2aa521763440000000104b8afd7a2324858a05a,
    0x70528a81c36d898313222eea7014e0315c256016a244c763440000000104b8afd7a2324870605a
  ]

set_option maxRecDepth 4096 in
private def certRRRLRLR : BTree :=
  .leaf [
    0x15843644510aa98c3054885a8c0da80c42d50b0e222216c21a8d110f833142a4b522363440000000104b8afd7a92e406090ba,
    0x1530360a910eac21b222887a8c61a80c43d50b0e22221ec21a8d110fa2c14264c893363440000000104b8afd7a92e407070ba,
    0x54c0d82a44358d111a22312c4c8898318633184a9d84c563440000000104b8afd7a92e5070703a,
    0x539414e462d2d08a3221d2c6888d1118a3518152564b563440000000104b8afd7a9324870703a,
    0x74c41c28453d7084e22229dd21488b10b616143362a9c363440000000104b8afd7ac2a486060ba,
    0x294c44e030dc057847a9893363440000000104b8afd7ac2a4878605a,
    0x2346951887595322328463c0d1a54621cac4c88991190150c464a89c363440000000104b8afd7ac2a4878709a,
    0x12b40c4588c995306328463322a88b82341032b8d11150150c464a89c363440000000104b8afd7ac2e4078709a,
    0x74c41c28452d29889c221ce94e04e030da3218336a521763440000000104b8afd7ac324858a05a,
    0x74c41c28454d7084e2222a5942541991043218336a521763440000000104b8afd7ac324860a03a,
    0x1a988a1621c0d4e050b10eeac2c3460889a5a1146443bd4606d42222696a051910e12a0cc45888317340156b72236344000000400cb8afd7ac324860a09a,
    0x68d80270c48b34449912342a7084e1115e06149b148da363440000000104b8afd8202a5060907a,
    0x88b186a18c8b1a22340c6454e029c222dac4c1899117e06149b148da363440000000104b8afd820324060907a,
    0x254c18983112cab028c889981aa4b5043ad8d111a06326c4c1898318406342363694363440000000104b8afd8222c4070a07a,
    0x35a11460c52a10d68386296a8c8519117e020c9715b13363440000000104b8afd8222c4078707a,
    0x44e905390cc020c9715b13363440000000104b8afd8222c5058707a,
    0x12b40c4c18ac113a4c4c434c09d262621caa7084e0316c02109b13715363440000000104b8afd8222c5070607a,
    0x6b4228c88a945ca194244dd50b0e222222a8c851911820508952b72a363440000000104b8afd822324458a07a
  ]

private def certRRRLRL : BTree := .node 18 certRRRLRLL certRRRLRLR

set_option maxRecDepth 4096 in
private def certRRRLRRL : BTree :=
  .leaf [
    0x254c189911112b40c4c18ab421ae264454589831322306a7014e0315e02109b13715363440000000104b8afd822324470607a,
    0x1530365411101c2aa2c488811aa6344437d29889c061be94e04e110ec0358152b72a363440000000104b8afd82a324070a07a,
    0x463a438a29a94c44e110d82a101715953363440000000104b8afd82c2c4078707a,
    0x142ea2e08ab35a81380c38d29889c221c5032b458915613141b1372a363440000000104b8afd82c324458a07a,
    0x4458dc44464c7422e142222508b8117114358032aa4d9963440000000104b8afdc9f324470a07a,
    0xd71068890b8205462abaa3363440000000104b8afdcae445058707a,
    0xd6a06a030b21094332ab13363440000000104b8afdcb0445058707a,
    0x5d50270885a2e8522644561750913222aa561189911552b40c4c88ac100a51aa44dd36344000000400cb8afdcb0445070707a,
    0xa6341a22468d4630c88a346b46062231a3634438888d10550da961ccab1a20000000081bb15a9901a324860903b,
    0xb1a21a2246cd8d10d18234ec6886a111a5634446888d104569a9614ceb1a20000000081e36589901a304860a03b,
    0x58d10d11236ac6886a111ab634434608d4101af22da3a5b1a20000000081e365a9901a305060803b,
    0x21a9850b11ad054ca8198d8b1a21a8446b4a0b51306362c68888871a55a3046888d116009969a335b1a200000000820b658a109b305068605b,
    0x58d10d11236ec6886a111b1634434608d711505a2dc362b1a200000000820bb589901a324c60803b,
    0x2c68868891b9634444c88d40500ecaaa25cb1a20000000082336569519a304878703b,
    0x2c68868891bb634444c88d50700d44d1b4cb1a2000000008233656a101a304860a03b,
    0x2c68868891bd282d15188d806809a961ccab1a20000000082336589901a304860a03b,
    0x1634434608df86a62328473d8d11132235ac68888871a7518c46118d10142cbaaa873b1a20000000082336589919b304878605b,
    0xb1a21a224703a8890b42366c6888d111a7594246118d1016cec6aa25cb1a2000000008233b569519a2e4478903b
  ]

set_option maxRecDepth 4096 in
private def certRRRLRRR : BTree :=
  .leaf [
    0xb1a21a3047158d10d112386c68888871af634446428d40440d38a526bb1a2000000008233b589919b2a4c78805b,
    0xb1a21a3047258d10d11238ec68888871b1634446428d50152cb52654bb1a2000000008233b58a109b2a4c68a05b,
    0x404d4d1526bb1a2000000008233b6aa92232e4c78605b,
    0x4e521c2846a395031a22356354870a11ab634446888d40150ec71226bb1a2000000008233b6ab12a32e4c78703b,
    0x1ca1181a31af18a8c4438d70090f24ed919b1a2000000008233b6ab529f2e445890bb,
    0x402ee5ac4e1b1a2000000008233b6ab529f2e4c5870bb,
    0x2c68868891cb634446888d70312ecab2a5cb1a20000000082340569519a304878703b,
    0x2c68868891cd634446888d80450d44f154cb1a2000000008234056a101a304860a03b,
    0x2c68868891cf6340c6888d80406d48a226bb1a200000000823406a9519a2e4c78703b,
    0x1ca8181331ab538438888dd0210d1752a63b1a200000000823406aa92232e4478609b,
    0x408d4d1226bb1a200000000823406aa92232e4c78605b,
    0x158c860c51a9538438888dc0404ea6a990bb1a200000000823406aa941f2e4458a09b,
    0x40cec8b14cdb1a200000000823406aa941f2e4c58a05b,
    0x28e96a111c48394c4c18e2563054644710ae229c0638a88d18d111c55380b8818e212805a45caa1b1a200000000823406ac55a32e4478609b,
    0x33508e10a375ca1188171b1438538888e40587948d2275b1a2000000008234074a93a32a4c78805b,
    0x1a88cc4652f2b1a2000000008234074ad29f30485870bb,
    0x33428cc0a399ca8181951ab538438888e406059a8d4275b1a2000000008234074ad2a32a4878709b,
    0x314a8d406396a70871111c7634446888d707052a95325cb1a2000000008234074ad2a3304878703b
  ]

private def certRRRLRR : BTree := .node 18 certRRRLRRL certRRRLRRR

private def certRRRLR : BTree := .node 36 certRRRLRL certRRRLRR

private def certRRRL : BTree := .node 72 certRRRLL certRRRLR

set_option maxRecDepth 4096 in
private def certRRRRLLL : BTree :=
  .leaf [
    0x33428cc0a39558c862231a9538438888e20210d18b454bb1a2000000008234074ad4202a4860a09b,
    0x314a8d40639aa70871111c3634446888d802911189b54cb1a2000000008234074ad420304860a03b,
    0x33508e10a371ca1188171af438538888e20290ca4f4561b1a2000000008234074b53a02a4c6080bb,
    0xd0ec312a73b1a2000000008234074bd4a3304878703b,
    0x1538438818e10110cc8b2363b1a2000000008234074bd59f304858a05b,
    0x1100cd29a929b1a2000000008234074bd69f30485870bb,
    0x58d10d1123a9ca5066051cf438538888e403105cb1b48db1a2000000008234074c15232a4c78805b,
    0xb1a21a224741ae208b8237e970271111bf602d27088d303105cb1b48db1a2000000008234074c15232c4c78803b,
    0x2c68868891d3438538888e301106c51b88db1a2000000008234074c1523304078805b,
    0x58d10d1123b058ca66211cb438538888e215808c2e3b51b1a2000000008234074c16a02a4c6080bb,
    0x2c68868891d7438538888e115808c2e3b51b1a2000000008234074c16a030406080bb,
    0x158c830351bb5380b8888dd12805a45b911b1a2000000008234074c551f2c4858a09b,
    0x58d10d1123b558c831a11b9538438888e201a05466d4e1b1a2000000008234074c55a02a4860a09b,
    0x95304a7047758d10d1123b958c151911c9538438818e401505c45baa1b1a2000000008234074c55a32c4878609b,
    0xb1a21a30477b3444ca823b958c851911bf5380b8888dfb1065a8446b0a8405da5b4a1b1a2000000200634074c55a32c4878709b,
    0x58d111162376c68888871b9634444c88da0600d19958e9b1a200000000825b65694f9e30485870bb,
    0x1634444588dfb1a22221c6f43530e22235ac68888871b34c6846428d1060099b1ad91b1a200000000825b6589901e30486060bb,
    0x2c68889911c7634444588e100ab1a2da3a5b1a200000000825bb589901a324c60803b
  ]

set_option maxRecDepth 4096 in
private def certRRRRLLR : BTree :=
  .leaf [
    0xb1a2226447258d11116238ac68888871b7634446428da045099cdc561b1a200000000825bb589901e2a4c6080bb,
    0x9532210d46ca76110346365a94888871b3634446888d90402d5a94d99b1a200000000825bb6a94f9e2e445890bb,
    0x9532210d46d27291014e36ac6888d111b4d58444c18da0090d48956e9b1a200000000825bb6a94f9e2e4c5870bb,
    0x58d11116239ac68888871cb634446888db0152cd8958f1b1a200000000825c05694f9e30485870bb,
    0x4a0b5016a396c68888871cf6340c6818db0110cc8956e9b1a200000000825c06a94f9e2e4c5870bb,
    0x1d2a070a11bd054c95038d808305d52c253b1a200000000825c06a9d01a2e4c60a03b,
    0xe95038508df9416a328473276111322366c4c18d031c10d4c35088d603108c79d529b1a200000000825c06a9d01e2e4c6060bb,
    0x466a22271b1054c95038d80808ec5616cab1a200000000825c06aad01a2e4c60a03b,
    0x1d2a085a11ad282d42988db7604614c469d68c11a2234e1a986a111ad6340c6888db01908cadab11b1a200000000825c06aad01e2e4c6060bb,
    0x7511190a4703b023084e34eb4606a111c15c0544c88d30290caa946e1b1a200000000825c074a8f9e2c4c5880bb,
    0xb1a22221c74294325462382970271111b35a3035088e00288545616cab1a200000000825c074c151f2c4c5880bb,
    0x2c68888b11d7634444438e915005c52988bb1a200000000825c074c151f305058805b,
    0x58d1111623b2c68888871d4cd4228c18da0306d45a1b4bb1a200000000825c074c151f324c58805b,
    0x2c68888b11dcac6428c88e70580ac66d4e1b1a200000000825c074c55a02a4860a09b,
    0x4a98313223bac68888871db538438888db0182557344e9b1a200000000825c074c55a0324860609b,
    0x2521a80b51cf634446888de1440c9a94d99b1a200000000825c55694f9e2e445890bb,
    0x1634446888e108505caaa25cb1a200000000825c5569511a324870703b,
    0x58d11190a396c6888d111c5634446428dc01c0898dd4a9b1a200000000825c5569511e2a487070bb
  ]

private def certRRRRLL : BTree := .node 18 certRRRRLLL certRRRRLLR

set_option maxRecDepth 4096 in
private def certRRRRLRL : BTree :=
  .leaf [
    0xae029c2846fd8d11190a382c6888d111bf4851c6508d101e0898deaa1b1a200000000825c5569511e2e447060bb,
    0x1634446888e318211d4d190db1a200000000825c5569d01a324860903b,
    0x58d11190a39ac6888d111c9634446428dd10308971ab51b1a200000000825c5569d01e2a486090bb,
    0x2505a80b51cd634446888de1002cab14d99b1a200000000825c56a94f9e2e445890bb,
    0x1d2a068c11bd0d4c08ca8e708405d6aa25cb1a200000000825c56a9511a2e4470a03b,
    0x16340c6888e3010b1d696274b1a200000000825c56a9511a2e5070703b,
    0xb1a22321473a7291194236ac6818d111c9634446818dc01828c8dd4a9b1a200000000825c56a9511e2e407070bb,
    0x74a81a3046fca9911066366b11189831a7634446888df01828c8deab1b1a200000000825c56a9511e2e447060bb,
    0x16340c6888e108505c5a14cdb1a200000000825c56a9d01a2e5060903b,
    0x9416a328472ca991184636ac6818d111c5634446818dd14028c79ab11b1a200000000825c56a9d01e2e406090bb,
    0x254c884351bb634446888dd1004ca314b59b1a200000000825c56aa8f9e2e445890bb,
    0x12a60c4588e108065d8aa25cb1a200000000825c56aa911a2e4470a03b,
    0x9530622c4714a991106637ac21a89831b7634446888dc10088e2dd8a9b1a200000000825c56aa911e2e447060bb,
    0xd510870a8e1081119ad2a5cb1a200000000825c56aa92222e4070a05b,
    0x8cd4546236254c189831c70d4c08d18e702869996ac5cb1a200000000825c56aad11b2e4070a05b,
    0x1d2a089911ad2a60c4c88e495322260c6fd68c11a0635ac6888d111bf6340c6818e401a10a2dcaa1b1a200000000825c56aad11e2e447060bb,
    0xd51087118e314025a4ed919b1a200000000825c56ab129f2e4458a09b,
    0x254c884351b96340c6888dc02d0ca293919b1a200000000825c574a8f9e2c485890bb
  ]

set_option maxRecDepth 4096 in
private def certRRRRLRR : BTree :=
  .leaf [
    0xc5580cc51cf0875070a8e7028b1a694263b1a200000000825c574a911a2c5070803b,
    0x1610d44c88e300911d6aac63b1a200000000825c574a911a324470803b,
    0x4a427194237654c888b11bd610d44c88e403608c2dd8a9b1a200000000825c574a911e2a447080bb,
    0x75111c08c704a991116237ec05a89911bf634446888e003408c2dd4a9b1a200000000825c574a911e2c407080bb,
    0x250538d031c32a60c4c18e103065d8aa25cb1a200000000825c574ad11b2a4870a05b,
    0x9414e3444714a983132238ac21a89831c5634446818e202c08c2dd4a1b1a200000000825c574ad11e2c487060bb,
    0x12b40c21a8eb08811d2d2a63b1a200000000825c574bd4a2324070805b,
    0xa805cd52263b1a200000000825c574bd4a2324870703b,
    0x2c6888ca11db538438818d701085caa23abb1a200000000825c574bd59f324858905b,
    0x58d1119423b958434cc11d658b128c88e602046a71425db1a200000000825c574bd5a22a4870a05b,
    0x254c185a11dd538438818d8158072b13274b1a200000000825c574bd5a2324870605b,
    0x2c6888c851d5438528c88d50d006c51b88db1a200000000825c574c1522324070805b,
    0x2c6888c851d698b086a18e30308ac2e2751b1a200000000825c574c16202a5060809b,
    0x2c6888c851d90aa197108d4018254ce3b51b1a200000000825c574c1620324060809b,
    0x210e9a94d99b1a200000000825c57e94f9e2e445890bb,
    0x2505a8a225db1a200000000825c57e9511a324870703b,
    0x2c6888d031cf6340c6818e603028c8dd4a9b1a200000000825c57e9511e2a487070bb,
    0x2865a8aa263b1a200000000825c57e9911b2a4870605b
  ]

private def certRRRRLR : BTree := .node 18 certRRRRLRL certRRRRLRR

private def certRRRRL : BTree := .node 36 certRRRRLL certRRRRLR

set_option maxRecDepth 4096 in
private def certRRRRRLL : BTree :=
  .leaf [
    0x1d2a06a031bd5c0538818de02865a8aa263b1a200000000825c57e9911b2a4870a05b,
    0x3a818e222389d0a16a111c5598835088e2ae109c444710b4408c2eb48cb1a200000020065c57e9911b324870a05b,
    0x75111c40c6fba540d42237eb1116a031bf5c0538888df03028d8dd4a1b1a200000000825c57e9911e2c487060bb,
    0x3a818e222391d0a16a111c9598835088e4ae109c444720ac028d8dd4a1b1a200000020065c57e9911e2c487070bb,
    0x2e11a4e990eb1a200000000825c57e9d01a324860903b,
    0x2505a8c231cb6340c6818e501828c71ab51b1a200000000825c57e9d01e2a486090bb,
    0x3405cad2a5cb1a200000000825c57ea92222e4070a05b,
    0x19a144cc11cd538427088e6028a5a95225cb1a200000000825c57ea9222324470607b,
    0x20a5a99225db1a200000000825c57ea9222324870605b,
    0x360ec2a42d5b1a200000000825c57ea931f324858905b,
    0xd510868c8e102e05ab12263b1a200000000825c57ea93222a4870a05b,
    0x19a844e031bb438527018dd01e06a712265b1a200000000825c57ea9322324870605b,
    0x19a144cc11cb538427088e501051e6b1b4cb1a200000000825c57ea939f324458907b,
    0x3611aa99b8cb1a200000000825c57ea939f324858905b,
    0x111194ea919b1a200000000825c57eb129f2e4458a09b,
    0x1025d5aa919b1a200000000825c57eb129f324858709b,
    0xd510868c8e3029099b354e1b1a200000000825c57eb13202a4860a09b,
    0x19a844e031b9438527018dc0211a951b571b1a200000000825c57eb1320324860609b
  ]

set_option maxRecDepth 4096 in
private def certRRRRRLR : BTree :=
  .leaf [
    0xac21a6218eb03305dd12a5cb1a200000000825c57ebd4a22e4070a05b,
    0x1634446888e903611aad4265b1a200000000825c57ebd4a22e5070703b,
    0x2c6888d111d5438527088dd02b05a95225cb1a200000000825c57ebd4a2324870703b,
    0x1634446888eb0a805eab44e1b1a200000000825c57ebd61f2e5058709b,
    0x2c6888d111d9438527088dc1501192aa919b1a200000000825c57ebd61f324858709b,
    0x2c6888d111db538427088e501406c5ab899b1a200000000825c57ec151f324458907b,
    0x2c6888d111dc8b94088b8de03508d85baa1b1a200000000825c57ec15222a4470a07b,
    0x1956051911b90d4c085a8dc00651d2d5c5cb1a200000000825c57ed12222c4070a07b,
    0x2115a0e151cacd1126608e500591ad9525cb1a200000000825c57ed12222c5070607b,
    0x1aa210d431c7054c98988e302b054aa4353b1a200000000825c57ed131f2c4858a09b,
    0x4ec2044cc69442b25c0a3821a9831311bee95035088df00385a91526bb1a200000000825c57ed13222c487060bb,
    0x6558146446ec15326262391aa210d431c2e95035088de00586a91325db1a200000000825c57ed13222c4870a03b,
    0x2a7084e111cecd1126608e602885aa9954cb1a200000000825c57ed139f2c5058907b,
    0x18a542d411cd2909c2138de19005a8e53aab1a200000000825c57ee551f2e445890bb,
    0x298d088871e16260a6608f0b1a21a8447803426d4d0a66d8d10000000040f1b32589901a304860a03c,
    0x1ca5042171e12b40a3188f0b1a2234447802c2b33b112f58d1000000004105db556a101a2e5060903c,
    0x2c68868891e32b40b3108f0b1306264478008cc634d63658d1000000004119db5569519a2e4478903c,
    0xb1a21a2247900abb1c51135d8d1000000004119db5589519a2e4c78703c
  ]

private def certRRRRRL : BTree := .node 18 certRRRRRLL certRRRRRLR

set_option maxRecDepth 4096 in
private def certRRRRRRL : BTree :=
  .leaf [
    0xb1a21a2247980a3b1ab4a85d8d1000000004119db558a101a2e4c60a03c,
    0x58d10d1823d20a9985a11ed2b40b5018f0ad182344478020352b5112ed8d100000000411a035569d19b2e4c78605c,
    0xb1a21a2247a8384aa54992e58d100000000411a03a569519a304878703c,
    0xb1a21a2247b014c46275ac658d100000000411a03a56a101a304860a03c,
    0x2c68888871e2e52831118f0a6341c44478020270c6d5a8d8d100000000412ddb55694f9e2e445890bc,
    0x1634444588f3b1a22221c79020270c6ea54d8d100000000412ddb55894f9e2e4c5870bc,
    0x1634444588f6b1a22221c7a80ca32b8ea58d8d100000000412e03a5694f9e30485870bc,
    0xb1a22328479080238c6ec54d8d100000000412e2b5549111e2e447060bc,
    0xb1a223284798a0230bcd588d8d100000000412e2b5549cf9e2e445890bc,
    0x9416a02d47b00c230c6d5a8d8d100000000412e2b55694f9e2e445890bc,
    0x2c6888ca11e9634446428f1a8c62340c780a0428e6e550d8d100000000412e2b5569511e2e447060bc,
    0x1d44470231e3634446888f1a8332260c78018230e6ea54d8d100000000412e2ba549111e2c407080bc,
    0x101aa54992f58d100000000412e2ba569511a324870703c,
    0x1634446428f5b1a22340c79014230e6ea50d8d100000000412e2ba569511e2a487070bc,
    0x182a6679aa658d100000000412e2ba569d01a324860903c,
    0x1634446428f6b1a22340c7980c428baec88d8d100000000412e2ba569d01e2a486090bc,
    0xb1a2234447a818230c6ec54d8d100000000412e2bf549111e2e447060bc,
    0xb1a2234447b00c230b8d5a8d8d100000000412e2bf549cf9e2e445890bc
  ]

set_option maxRecDepth 4096 in
private def certRRRRRRR : BTree :=
  .leaf [
    0xb1a0634447b0042c646ea54d8d100000000412e2bf689111e2c487060bc,
    0xd71044391e34b8127088f1688b210d4788c0232cada4658d100000000412e2bf72bd4a22a487070bc,
    0xc01b1caca4658d100000000412e2bf72bd4a22e5070703c,
    0x66a10b884798c02b1caca4658d100000000412e2bf72bd4a2324870703c,
    0x4017a5594acd8d100000000412e2bf72bd61f2e5058709c,
    0x66a10b884790403c61515acd8d100000000412e2bf72bd61f324858709c,
    0xa9c2138447a8c0336435368d8d100000000412e2bf72c151f324458907c,
    0x5630518c47b0c023642dd50d8d100000000412e2bf72c15222a4470a07c,
    0xac6423188f4a9c0538447a5883311623d0408631d2e6a8d8d100000010032e2bf72c1522324470a07c,
    0xa634232147bd8d10d1823dc60d468dd542ec68800000002082edab156a101a2e5060903d,
    0x7294140cc7bc66a099823dc008e863752a6c6880000000209715d34549111e2c407080bd,
    0x8ca6b79286c6880000000209715d34569111e2c487060bd,
    0x10a65d76446c6880000000209715d34569cf9e2c485890bd,
    0x7294142c47bd68c11a223dc008d863752c6c6880000000209715fb4549911e2c487060bd,
    0x608c663762a6c6880000000209715fb9549111e2e447060bd,
    0x30b199c6ad46c6880000000209715fb9549cf9e2e445890bd,
    0x2c68868891f00173585e691b63440000000104680e9a30549d19a2c4c78803e,
    0x99d0e965499b1a200000000825c57ee59af529911e2a487070bf
  ]

private def certRRRRRR : BTree := .node 18 certRRRRRRL certRRRRRRR

private def certRRRRR : BTree := .node 36 certRRRRRL certRRRRRR

private def certRRRR : BTree := .node 72 certRRRRL certRRRRR

private def certRRR : BTree := .node 144 certRRRL certRRRR

private def certRR : BTree := .node 287 certRRL certRRR

private def certR : BTree := .node 574 certRL certRR

private def cert : BTree := .node 1148 certL certR

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_48 : checkRange cert 0 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_48_48 : checkRange cert 48 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_96_48 : checkRange cert 96 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_48_96 : checkRange cert 48 96 = true := checkRange_add rfl rfl checked_48_48 checked_96_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_144 : checkRange cert 0 144 = true := checkRange_add rfl rfl checked_0_48 checked_48_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_144_48 : checkRange cert 144 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_192_48 : checkRange cert 192 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_240_48 : checkRange cert 240 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_192_96 : checkRange cert 192 96 = true := checkRange_add rfl rfl checked_192_48 checked_240_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_144_144 : checkRange cert 144 144 = true := checkRange_add rfl rfl checked_144_48 checked_192_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_288 : checkRange cert 0 288 = true := checkRange_add rfl rfl checked_0_144 checked_144_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_288_48 : checkRange cert 288 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_336_48 : checkRange cert 336 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_384_48 : checkRange cert 384 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_336_96 : checkRange cert 336 96 = true := checkRange_add rfl rfl checked_336_48 checked_384_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_288_144 : checkRange cert 288 144 = true := checkRange_add rfl rfl checked_288_48 checked_336_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_432_48 : checkRange cert 432 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_480_48 : checkRange cert 480 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_528_48 : checkRange cert 528 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_480_96 : checkRange cert 480 96 = true := checkRange_add rfl rfl checked_480_48 checked_528_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_432_144 : checkRange cert 432 144 = true := checkRange_add rfl rfl checked_432_48 checked_480_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_288_288 : checkRange cert 288 288 = true := checkRange_add rfl rfl checked_288_144 checked_432_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_576 : checkRange cert 0 576 = true := checkRange_add rfl rfl checked_0_288 checked_288_288

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_576_48 : checkRange cert 576 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_624_48 : checkRange cert 624 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_672_48 : checkRange cert 672 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_624_96 : checkRange cert 624 96 = true := checkRange_add rfl rfl checked_624_48 checked_672_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_576_144 : checkRange cert 576 144 = true := checkRange_add rfl rfl checked_576_48 checked_624_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_720_48 : checkRange cert 720 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_768_48 : checkRange cert 768 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_816_48 : checkRange cert 816 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_768_96 : checkRange cert 768 96 = true := checkRange_add rfl rfl checked_768_48 checked_816_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_720_144 : checkRange cert 720 144 = true := checkRange_add rfl rfl checked_720_48 checked_768_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_576_288 : checkRange cert 576 288 = true := checkRange_add rfl rfl checked_576_144 checked_720_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_864_48 : checkRange cert 864 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_912_48 : checkRange cert 912 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_960_48 : checkRange cert 960 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_912_96 : checkRange cert 912 96 = true := checkRange_add rfl rfl checked_912_48 checked_960_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_864_144 : checkRange cert 864 144 = true := checkRange_add rfl rfl checked_864_48 checked_912_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1008_48 : checkRange cert 1008 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1056_48 : checkRange cert 1056 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1104_48 : checkRange cert 1104 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1056_96 : checkRange cert 1056 96 = true := checkRange_add rfl rfl checked_1056_48 checked_1104_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1008_144 : checkRange cert 1008 144 = true := checkRange_add rfl rfl checked_1008_48 checked_1056_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_864_288 : checkRange cert 864 288 = true := checkRange_add rfl rfl checked_864_144 checked_1008_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_576_576 : checkRange cert 576 576 = true := checkRange_add rfl rfl checked_576_288 checked_864_288

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_1152 : checkRange cert 0 1152 = true := checkRange_add rfl rfl checked_0_576 checked_576_576

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1152_48 : checkRange cert 1152 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1200_48 : checkRange cert 1200 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1248_48 : checkRange cert 1248 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1200_96 : checkRange cert 1200 96 = true := checkRange_add rfl rfl checked_1200_48 checked_1248_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1152_144 : checkRange cert 1152 144 = true := checkRange_add rfl rfl checked_1152_48 checked_1200_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1296_48 : checkRange cert 1296 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1344_48 : checkRange cert 1344 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1392_48 : checkRange cert 1392 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1344_96 : checkRange cert 1344 96 = true := checkRange_add rfl rfl checked_1344_48 checked_1392_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1296_144 : checkRange cert 1296 144 = true := checkRange_add rfl rfl checked_1296_48 checked_1344_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1152_288 : checkRange cert 1152 288 = true := checkRange_add rfl rfl checked_1152_144 checked_1296_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1440_48 : checkRange cert 1440 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1488_48 : checkRange cert 1488 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1536_48 : checkRange cert 1536 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1488_96 : checkRange cert 1488 96 = true := checkRange_add rfl rfl checked_1488_48 checked_1536_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1440_144 : checkRange cert 1440 144 = true := checkRange_add rfl rfl checked_1440_48 checked_1488_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1584_48 : checkRange cert 1584 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1632_48 : checkRange cert 1632 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1680_48 : checkRange cert 1680 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1632_96 : checkRange cert 1632 96 = true := checkRange_add rfl rfl checked_1632_48 checked_1680_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1584_144 : checkRange cert 1584 144 = true := checkRange_add rfl rfl checked_1584_48 checked_1632_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1440_288 : checkRange cert 1440 288 = true := checkRange_add rfl rfl checked_1440_144 checked_1584_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1152_576 : checkRange cert 1152 576 = true := checkRange_add rfl rfl checked_1152_288 checked_1440_288

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1728_48 : checkRange cert 1728 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1776_48 : checkRange cert 1776 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1824_48 : checkRange cert 1824 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1776_96 : checkRange cert 1776 96 = true := checkRange_add rfl rfl checked_1776_48 checked_1824_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1728_144 : checkRange cert 1728 144 = true := checkRange_add rfl rfl checked_1728_48 checked_1776_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1872_48 : checkRange cert 1872 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1920_48 : checkRange cert 1920 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1968_48 : checkRange cert 1968 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1920_96 : checkRange cert 1920 96 = true := checkRange_add rfl rfl checked_1920_48 checked_1968_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1872_144 : checkRange cert 1872 144 = true := checkRange_add rfl rfl checked_1872_48 checked_1920_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1728_288 : checkRange cert 1728 288 = true := checkRange_add rfl rfl checked_1728_144 checked_1872_144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2016_48 : checkRange cert 2016 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2064_48 : checkRange cert 2064 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2112_48 : checkRange cert 2112 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2064_96 : checkRange cert 2064 96 = true := checkRange_add rfl rfl checked_2064_48 checked_2112_48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2016_144 : checkRange cert 2016 144 = true := checkRange_add rfl rfl checked_2016_48 checked_2064_96

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2160_48 : checkRange cert 2160 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2208_48 : checkRange cert 2208 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2256_41 : checkRange cert 2256 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2208_89 : checkRange cert 2208 89 = true := checkRange_add rfl rfl checked_2208_48 checked_2256_41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2160_137 : checkRange cert 2160 137 = true := checkRange_add rfl rfl checked_2160_48 checked_2208_89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_2016_281 : checkRange cert 2016 281 = true := checkRange_add rfl rfl checked_2016_144 checked_2160_137

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1728_569 : checkRange cert 1728 569 = true := checkRange_add rfl rfl checked_1728_288 checked_2016_281

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_1152_1145 : checkRange cert 1152 1145 = true := checkRange_add rfl rfl checked_1152_576 checked_1728_569

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem checked_0_2297 : checkRange cert 0 2297 = true := checkRange_add rfl rfl checked_0_1152 checked_1152_1145

private def rootRow : Row := decodeRow 0x22c6a34400091634e2200048b1a6a10002458d346000122c69a220009a2351a20004d11a7110002688d350800134469a300009a234d110004d81a8d100026c0d388800136069a840009b034d180004d81a68880026c61468800136309c440009b184d420004d8c268c00026c613444001363423440009b1a0e220004d8d06a100026c68346000136341a22000d22351a20006911a7110003488d3508001a4469a30000d2234d110006981a8d100034c0d3888001a6069a84000d3034d180006981a68880034c614688001a6309c44000d3184d42000698c268c00034c613444001a6342344000d31a0e22000698d06a100034c683460001a6341a22000d84351a20006c21a7110003610d3508001b0869a30000d8434d110006c2c28d1000361613888001b0b09a84000d8584d180006c2c2688800361684688001b0b41c44000d85a0d420006c2d068c000361683444001b190a344000d8c84e220006c6426a1000363213460001b1909a22000d8ca11a20006c650711000363283508001b1941a30000d8ca0d110006c6888d1000363443888001b1a21a84000d8d10d180006c68868880020

private theorem root_get : cert.row? 0 = some rootRow := by rfl

private theorem checks : ∀ i < rowsCount, checkIdx cert i = true :=
  fun i hi => checkRange_mem checked_0_2297 (Nat.zero_le i) (by simpa [rowsCount] using hi)

end E19InnerPairs

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  E19InnerPairs.solve E19InnerPairs.root_get rfl E19InnerPairs.checks
