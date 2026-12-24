import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

/-! Split the 8-short-block scan into four balanced root batches. -/

namespace E19EightShortBlocks

open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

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
private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih



private def readMask (m : Nat) : List Point → Nat
  | [] => 0
  | i :: is => Nat.bit (m.testBit i.val) (readMask m is)

private theorem readMask_lt (m : Nat) (xs : List Point) :
    readMask m xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    rw [List.length_cons, Nat.pow_succ]
    cases hb : m.testBit a.val <;> simp only [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega

private theorem readMask_bit {m : Nat} {xs : List Point} {i : Nat} (hi : i < xs.length) :
    (readMask m xs).testBit i = m.testBit (xs[i]'hi).val := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => cases hb : m.testBit a.val <;> simp [readMask, hb, Nat.bit, Bool.cond_false, Bool.cond_true]
    | succ i =>
      have h := ih (i := i) (by simpa using hi)
      rw [readMask, Nat.testBit_add_one]
      cases hb : m.testBit a.val <;> simp only [hb, Nat.bit, Bool.toNat_false,
        Bool.toNat_true, List.getElem_cons_succ] <;>
        simpa [show (2 * readMask m l + 1) / 2 = readMask m l by omega,
          show (2 * readMask m l) / 2 = readMask m l by omega] using h

private def rowOrder : List Point := List.finRange 12

private noncomputable def rowEquiv {xs : List Point} (hx : xs.Perm rowOrder) : Point ≃ Point :=
  (finCongr (hx.length_eq.trans (by decide)).symm).trans
    (List.Nodup.getEquivOfForallMemList (l := xs)
      (hx.nodup_iff.mpr (by decide))
      (fun i => hx.mem_iff.mpr (by simp [rowOrder])))

private theorem decode_readMask (m : Nat) {xs : List Point} (hx : xs.Perm rowOrder) :
    decode12 (readMask m xs) = (decode12 m).map (rowEquiv hx).symm.toEmbedding := by
  ext i
  have hi : i.val < xs.length := by have h := hx.length_eq; change xs.length = 12 at h; omega
  simp only [decode12, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  rw [readMask_bit hi]
  change m.testBit (rowEquiv hx i).val = true ↔
    ∃ a, m.testBit a.val = true ∧ (rowEquiv hx).symm a = i
  constructor
  · intro h
    exact ⟨_, h, (rowEquiv hx).symm_apply_apply i⟩
  · rintro ⟨a, ha, he⟩
    rw [← he, Equiv.apply_symm_apply]
    exact ha

private def digit (a : Nat) : Nat := 4096 * count12 a + a

private def better (bs alt : List Nat) (ord : List Point) : Bool :=
  alt.isPerm bs && ord.isPerm rowOrder &&
    (bs.map digit).lex ((alt.map (fun a => readMask a ord)).map digit)

private def pop (m : Nat) : Nat :=
  let s := m - ((m >>> 1) &&& 1365)
  let t := (s &&& 819) + ((s >>> 2) &&& 819)
  let u := (t + (t >>> 4)) &&& 3855
  (u + (u >>> 8)) &&& 31

private def refineRows (groups : List Nat) (c : Nat) : List Nat :=
  groups.flatMap fun g =>
    let yes := g &&& c
    let no := g ^^^ yes
    (if yes == 0 then [] else [yes]) ++ (if no == 0 then [] else [no])

private def groupMask (c : Nat) (groups : List Nat) : Nat :=
  groups.foldl (fun a g =>
    let n := pop g
    let k := pop (g &&& c)
    (a <<< n) ||| (((1 <<< k)-1) <<< (n-k))) 0

private def orderFromGroups (groups : List Nat) : List Point :=
  groups.reverse.flatMap fun g => rowOrder.filter fun i => g.testBit i.val

private theorem pop_eq_count12 (m : Nat) (hm : m < 4096) : pop m = count12 m := by
  have h : (List.range 4096).all (fun k => pop k == count12 k) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h m (List.mem_range.mpr hm))

private theorem and_lt_4096 {g c : Nat} (hg : g < 4096) : g &&& c < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hg

private theorem xor_and_lt_4096 {g c : Nat} (hg : g < 4096) : g ^^^ (g &&& c) < 4096 :=
  Nat.xor_lt_two_pow (n := 12) hg (and_lt_4096 hg)

private theorem count12_eq_card_decode12 {x : Nat} (hx : x < 4096) :
    count12 x = (decode12 x).card := by
  calc count12 x = count12 (encode12 (decode12 x)) := by rw [encode12_decode12 hx]
    _ = (decode12 x).card := count12_encode12 _

private def searchBetter :
    List Nat → List Nat → List Nat → Bool
  | [], _, _ => false
  | b :: tail, rem, groups =>
    rem.any fun c =>
      if pop c != pop b then false
      else
        let v := groupMask c groups
        if Nat.blt b v then true
        else v == b && searchBetter tail (rem.erase c) (refineRows groups c)

private def smaller (bs : List Nat) : Bool :=
  searchBetter bs bs [4095]

private theorem readMask_lt_pow (m : Nat) (xs : List Point) :
    readMask m xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    simp only [readMask, List.length_cons, Nat.pow_succ]
    cases m.testBit a.val <;> simp [Nat.bit] <;> omega

private theorem readMask_append (m : Nat) (xs ys : List Point) :
    readMask m (xs ++ ys) = readMask m xs ||| (readMask m ys <<< xs.length) := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    apply Nat.eq_of_testBit_eq; intro i
    rw [List.cons_append]
    by_cases hi : i < (a :: (l ++ ys)).length
    · rw [readMask_bit hi]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.not_le.mpr (Nat.zero_lt_succ l.length), Bool.false_and, Bool.or_false]
        cases hb : m.testBit a.val <;> simp [readMask, hb, Nat.bit]
      | succ i =>
        have hi' : i < (l ++ ys).length := by simpa using hi
        have h1 : (readMask m (a :: l)).testBit (i + 1) = (readMask m l).testBit i := by
          rw [readMask, Nat.testBit_add_one]
          cases m.testBit a.val <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true]
          · simp [show (2 * readMask m l) / 2 = readMask m l by omega]
          · simp [show (2 * readMask m l + 1) / 2 = readMask m l by omega]
        have h2 : (readMask m (l ++ ys)).testBit i =
            ((readMask m l).testBit i || (readMask m ys <<< l.length).testBit i) := by
          rw [ih, Nat.testBit_or]
        rw [Nat.testBit_or, h1, List.getElem_cons_succ, ← readMask_bit hi', h2]
        simp only [Nat.testBit_shiftLeft, List.length_cons, Nat.add_le_add_iff_right,
          Nat.add_sub_add_right]
    · have hge : (a :: (l ++ ys)).length ≤ i := Nat.not_lt.mp hi
      have hge' : l.length + 1 + ys.length ≤ i := by
        simp only [List.length_cons, List.length_append] at hge; omega
      have hl : readMask m (a :: (l ++ ys)) < 2 ^ i :=
        (readMask_lt_pow m _).trans_le (Nat.pow_le_pow_right (by decide) hge)
      have hl1 : readMask m (a :: l) < 2 ^ i :=
        (readMask_lt_pow m _).trans_le (Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons]; omega))
      rw [Nat.testBit_lt_two_pow hl, Nat.testBit_or, Nat.testBit_lt_two_pow hl1,
        Bool.false_or, Nat.testBit_shiftLeft]
      have hl2 : readMask m ys < 2 ^ (i - (a :: l).length) :=
        (readMask_lt_pow m ys).trans_le (Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons]; omega))
      rw [Nat.testBit_lt_two_pow hl2, Bool.and_false]

private theorem groupList_len (g : Nat) (hg : g < 4096) :
    (rowOrder.filter fun i => g.testBit i.val).length = pop g := by
  have h : (rowOrder.filter fun i => g.testBit i.val).toFinset = decode12 g := by
    ext x; simp [rowOrder, decode12]
  have hnd : (rowOrder.filter fun i => g.testBit i.val).Nodup :=
    (List.nodup_finRange 12).filter _
  calc (rowOrder.filter fun i => g.testBit i.val).length
      = (rowOrder.filter fun i => g.testBit i.val).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = (decode12 g).card := congrArg Finset.card h
    _ = count12 g := (count12_eq_card_decode12 hg).symm
    _ = pop g := (pop_eq_count12 g hg).symm

private theorem readMask_const_true (m : Nat) (xs : List Point)
    (h : ∀ i ∈ xs, m.testBit i.val = true) :
    readMask m xs = (1 <<< xs.length) - 1 := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    have ha : m.testBit a.val = true := h a (by simp)
    have hl := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [readMask, ha, Nat.bit, Bool.cond_true, List.length_cons, hl, Nat.shiftLeft_eq, one_mul]
    have hpos : 1 ≤ 2 ^ l.length := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ]; omega

private theorem readMask_const_false (m : Nat) (xs : List Point)
    (h : ∀ i ∈ xs, m.testBit i.val = false) :
    readMask m xs = 0 := by
  induction xs with
  | nil => simp [readMask]
  | cons a l ih =>
    have ha : m.testBit a.val = false := h a (by simp)
    have hl := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [readMask, ha, Nat.bit, Bool.cond_false, hl, Nat.mul_zero]

private def ValidGroups (groups : List Nat) : Prop :=
  (∀ g ∈ groups, g < 4096) ∧
  groups.Pairwise (fun a b => a &&& b = 0) ∧
  groups.foldr (· ||| ·) 0 = 4095

private def ConstOn (c : Nat) (groups : List Nat) : Prop :=
  ∀ g ∈ groups, g &&& c = g ∨ g &&& c = 0

private theorem pop_split {g c : Nat} (hg : g < 4096) :
    pop (g &&& c) + pop (g ^^^ (g &&& c)) = pop g := by
  have h1 := and_lt_4096 (c := c) hg
  have h2 := xor_and_lt_4096 (c := c) hg
  rw [pop_eq_count12 _ h1, pop_eq_count12 _ h2, pop_eq_count12 _ hg,
      count12_eq_card_decode12 h1, count12_eq_card_decode12 h2, count12_eq_card_decode12 hg]
  have hd : Disjoint (decode12 (g &&& c)) (decode12 (g ^^^ (g &&& c))) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [decode12, mem_filter, mem_univ, true_and, Nat.testBit_and, Nat.testBit_xor] at hp1 hp2
    cases hg' : g.testBit p.val <;> cases hc' : c.testBit p.val <;> simp_all
  have hu : decode12 (g &&& c) ∪ decode12 (g ^^^ (g &&& c)) = decode12 g := by
    ext p; simp only [decode12, mem_union, mem_filter, mem_univ, true_and, Nat.testBit_and, Nat.testBit_xor]
    cases g.testBit p.val <;> cases c.testBit p.val <;> simp
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem mem_refineRows_cases {groups : List Nat} {c x : Nat}
    (hx : x ∈ refineRows groups c) :
    ∃ g ∈ groups, x = g &&& c ∨ x = g ^^^ (g &&& c) := by
  simp only [refineRows, List.mem_flatMap, List.mem_append] at hx
  obtain ⟨g, hg, hgx⟩ := hx
  refine ⟨g, hg, ?_⟩
  rcases hgx with h | h
  · cases hz : (g &&& c) == 0
    · simp only [hz, Bool.false_eq_true, if_false, List.mem_singleton] at h; exact Or.inl h
    · simp [hz] at h
  · cases hz : (g ^^^ (g &&& c)) == 0
    · simp only [hz, Bool.false_eq_true, if_false, List.mem_singleton] at h; exact Or.inr h
    · simp [hz] at h

private theorem refineRows_lt {groups : List Nat} (hlt : ∀ g ∈ groups, g < 4096) (c : Nat) :
    ∀ x ∈ refineRows groups c, x < 4096 := by
  intro x hx
  obtain ⟨g, hg, rfl | rfl⟩ := mem_refineRows_cases hx
  · exact and_lt_4096 (hlt g hg)
  · exact xor_and_lt_4096 (hlt g hg)

private theorem refineRows_valid {groups : List Nat} (hv : ValidGroups groups) (c : Nat) :
    ValidGroups (refineRows groups c) := by
  obtain ⟨hlt, hpw, hun⟩ := hv
  refine ⟨refineRows_lt hlt c, ?_, ?_⟩
  · have hsub_bits : ∀ g x, x ∈ (if (g &&& c) == 0 then [] else [g &&& c]) ++
        (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)]) →
        ∀ i, x.testBit i = true → g.testBit i = true := by
      intro g x hx i hi
      rcases List.mem_append.mp hx with h | h
      · cases hz : (g &&& c) == 0
        · simp only [hz, Bool.false_eq_true, if_false, List.mem_singleton] at h; subst h
          simp only [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1
        · simp [hz] at h
      · cases hz : (g ^^^ (g &&& c)) == 0
        · simp only [hz, Bool.false_eq_true, if_false, List.mem_singleton] at h; subst h
          simp only [Nat.testBit_xor, Nat.testBit_and] at hi
          cases hb : g.testBit i <;> simp [hb] at hi; rfl
        · simp [hz] at h
    have hstep_pw : ∀ g, ((if (g &&& c) == 0 then [] else [g &&& c]) ++
        (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])).Pairwise (fun a b => a &&& b = 0) := by
      intro g
      cases h1 : (g &&& c) == 0 <;> cases h2 : (g ^^^ (g &&& c)) == 0
      · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append,
          List.pairwise_cons, List.mem_singleton, forall_eq]
        refine ⟨?_, by simp⟩
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
        cases g.testBit i <;> cases c.testBit i <;> rfl
      · simp
      · simp
      · simp
    have hdisj : ∀ a b, a &&& b = 0 → ∀ x y,
        (∀ i, x.testBit i = true → a.testBit i = true) →
        (∀ i, y.testBit i = true → b.testBit i = true) → x &&& y = 0 := by
      intro a b hab x y hxa hyb
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hx : x.testBit i = true
      · by_cases hy : y.testBit i = true
        · have := congrArg (fun n => n.testBit i) hab
          simp [Nat.testBit_and, hxa i hx, hyb i hy] at this
        · simp [Bool.eq_false_iff.mpr hy]
      · simp [Bool.eq_false_iff.mpr hx]
    clear hlt hun
    induction groups with
    | nil => simp [refineRows]
    | cons g gs ih =>
      simp only [List.pairwise_cons] at hpw
      simp only [refineRows, List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨hstep_pw g, ih hpw.2, fun x hx y hy => ?_⟩
      simp only [List.mem_flatMap] at hy
      obtain ⟨g', hg', hy'⟩ := hy
      exact hdisj g g' (hpw.1 g' hg') x y (hsub_bits g x hx) (hsub_bits g' y hy')
  · have hpiece : ∀ g, ((if (g &&& c) == 0 then [] else [g &&& c]) ++
        (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])).foldr (· ||| ·) 0 = g := by
      intro g
      set y := g &&& c
      set n := g ^^^ y
      have hor : y ||| n = g := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [y, n, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
        cases g.testBit i <;> cases c.testBit i <;> rfl
      cases h1 : y == 0 <;> cases h2 : n == 0
      · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        exact hor
      · simp only [Bool.false_eq_true, if_true, if_false, List.append_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        have e2 := beq_iff_eq.mp h2; rw [e2, Nat.or_zero] at hor; exact hor
      · simp only [Bool.false_eq_true, if_true, if_false, List.nil_append, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        have e1 := beq_iff_eq.mp h1; rw [e1, Nat.zero_or] at hor; exact hor
      · simp only [if_true, List.nil_append, List.foldr_nil]
        have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
        rw [e1, e2, Nat.zero_or] at hor; exact hor
    have hfold : ∀ gs : List Nat, (refineRows gs c).foldr (· ||| ·) 0 = gs.foldr (· ||| ·) 0 := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        have hassoc : ∀ (l : List Nat) (acc : Nat), l.foldr (· ||| ·) acc = l.foldr (· ||| ·) 0 ||| acc := by
          intro l acc; induction l with
          | nil => simp
          | cons z zs ihz => simp [ihz, Nat.or_assoc]
        calc (refineRows (g :: gs) c).foldr (· ||| ·) 0
            = (((if (g &&& c) == 0 then [] else [g &&& c]) ++
                (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])) ++ refineRows gs c).foldr (· ||| ·) 0 := rfl
          _ = ((if (g &&& c) == 0 then [] else [g &&& c]) ++
                (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])).foldr (· ||| ·) ((refineRows gs c).foldr (· ||| ·) 0) :=
              List.foldr_append
          _ = g ||| gs.foldr (· ||| ·) 0 := by rw [hassoc, hpiece g, ih]
    rw [hfold, hun]

private theorem refineRows_const_self (groups : List Nat) (c : Nat) :
    ConstOn c (refineRows groups c) := by
  intro x hx
  obtain ⟨g, _, rfl | rfl⟩ := mem_refineRows_cases hx
  · left; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases g.testBit i <;> cases c.testBit i <;> rfl
  · right; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases g.testBit i <;> cases c.testBit i <;> rfl

private theorem refineRows_const_keep {groups : List Nat} {a : Nat}
    (ha : ConstOn a groups) (c : Nat) : ConstOn a (refineRows groups c) := by
  intro x hx
  obtain ⟨g, hg, rfl | rfl⟩ := mem_refineRows_cases hx
  · rcases ha g hg with h1 | h0
    · left; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h1; simp only [Nat.testBit_and] at hi ⊢
      cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
    · right; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h0; simp only [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
      cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
  · rcases ha g hg with h1 | h0
    · left; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h1; simp only [Nat.testBit_and, Nat.testBit_xor] at hi ⊢
      cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
    · right; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h0; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
      cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all

private theorem orderFromGroups_perm {groups : List Nat} (hv : ValidGroups groups) :
    (orderFromGroups groups).Perm rowOrder := by
  obtain ⟨hlt, hpw, hun⟩ := hv
  have hnd_row : rowOrder.Nodup := List.nodup_finRange 12
  have hnd : (orderFromGroups groups).Nodup := by
    have hpw_rev : groups.reverse.Pairwise (fun a b => a &&& b = 0) :=
      List.pairwise_reverse.mpr (hpw.imp fun h => by rwa [Nat.and_comm])
    have hgen : ∀ l : List Nat, l.Pairwise (fun a b => a &&& b = 0) →
        (l.flatMap fun g => rowOrder.filter fun i => g.testBit i.val).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons g gs ih =>
        simp only [List.pairwise_cons] at hl
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨hnd_row.filter _, ih hl.2, fun p hp q hq he => ?_⟩
        subst he
        simp only [List.mem_filter] at hp
        simp only [List.mem_flatMap, List.mem_filter] at hq
        obtain ⟨g', hg', _, hq'⟩ := hq
        have h0 := congrArg (fun n => n.testBit p.val) (hl.1 g' hg')
        simp [Nat.testBit_and, hp.2, hq'] at h0
    exact hgen groups.reverse hpw_rev
  apply (List.perm_ext_iff_of_nodup hnd hnd_row).mpr
  intro p
  simp only [orderFromGroups, List.mem_flatMap, List.mem_reverse, List.mem_filter]
  have hmem : p ∈ rowOrder := List.mem_finRange p
  simp only [hmem, true_and, iff_true]
  have hp4095 : (4095 : Nat).testBit p.val = true := by
    have := p.isLt; interval_cases p.val <;> decide
  rw [← hun] at hp4095
  clear hlt hpw hun hnd
  induction groups with
  | nil => simp at hp4095
  | cons g gs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at hp4095
    rcases hp4095 with hg | hgs
    · exact ⟨g, List.mem_cons_self, hg⟩
    · obtain ⟨g', hg', hp'⟩ := ih hgs
      exact ⟨g', List.mem_cons_of_mem _ hg', hp'⟩

private theorem groupMask_fold_shift (c : Nat) (gs : List Nat) (acc : Nat) :
    gs.foldl (fun a g =>
      let n := pop g
      let k := pop (g &&& c)
      (a <<< n) ||| (((1 <<< k) - 1) <<< (n - k))) acc =
    (acc <<< (gs.map pop).sum) |||
    gs.foldl (fun a g =>
      let n := pop g
      let k := pop (g &&& c)
      (a <<< n) ||| (((1 <<< k) - 1) <<< (n - k))) 0 := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.zero_shiftLeft, Nat.zero_or]
    rw [ih _, ih (((1 <<< pop (g &&& c)) - 1) <<< (pop g - pop (g &&& c)))]
    have hsh : ∀ x a b, (x <<< a) <<< b = x <<< (a + b) := fun x a b => by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
    rw [Nat.shiftLeft_or_distrib, hsh, Nat.or_assoc]

private theorem groupMask_cons (c g : Nat) (gs : List Nat) :
    groupMask c (g :: gs) =
      ((((1 <<< pop (g &&& c)) - 1) <<< (pop g - pop (g &&& c))) <<< (gs.map pop).sum) |||
      groupMask c gs := by
  unfold groupMask
  simp only [List.foldl_cons, Nat.zero_shiftLeft, Nat.zero_or]
  exact groupMask_fold_shift c gs (((1 <<< pop (g &&& c)) - 1) <<< (pop g - pop (g &&& c)))

private theorem orderFromGroups_len (gs : List Nat) (hlt : ∀ g ∈ gs, g < 4096) :
    (orderFromGroups gs).length = (gs.map pop).sum := by
  unfold orderFromGroups
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact groupList_len g (hlt g hg)

private theorem refineRows_pop_sum (gs : List Nat) (hlt : ∀ g ∈ gs, g < 4096) (c : Nat) :
    ((refineRows gs c).map pop).sum = (gs.map pop).sum := by
  have hpop0 : pop 0 = 0 := by decide
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hglt := hlt g List.mem_cons_self
    have hgslt : ∀ y ∈ gs, y < 4096 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have hih : (List.map pop (refineRows gs c)).sum = (List.map pop gs).sum := ih hgslt
    simp only [refineRows, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at hih ⊢
    rw [hih]
    set y := g &&& c
    set n := g ^^^ y
    have hps : pop y + pop n = pop g := pop_split (c := c) hglt
    have hp1 : ((if y == 0 then [] else [y]).map pop).sum +
        ((if n == 0 then [] else [n]).map pop).sum = pop g := by
      cases h1 : y == 0 <;> cases h2 : n == 0
      · simp [hps]
      · have e2 := beq_iff_eq.mp h2; rw [e2, hpop0] at hps; simp; omega
      · have e1 := beq_iff_eq.mp h1; rw [e1, hpop0] at hps; simp; omega
      · have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2; rw [e1, e2, hpop0] at hps; simp; omega
    rw [hp1]

private theorem readMask_of_const {a : Nat} {groups : List Nat}
    (hlt : ∀ g ∈ groups, g < 4096) (hc : ConstOn a groups) :
    readMask a (orderFromGroups groups) = groupMask a groups := by
  induction groups with
  | nil => simp [orderFromGroups, readMask, groupMask]
  | cons g gs ih =>
    have hglt : g < 4096 := hlt g List.mem_cons_self
    have hgslt : ∀ g' ∈ gs, g' < 4096 := fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')
    have hcs : ConstOn a gs := fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')
    have hord : orderFromGroups (g :: gs) =
        orderFromGroups gs ++ rowOrder.filter (fun i => g.testBit i.val) := by
      simp [orderFromGroups]
    rw [hord, readMask_append, ih hgslt hcs, orderFromGroups_len gs hgslt, groupMask_cons]
    have hval : readMask a (rowOrder.filter fun i => g.testBit i.val) =
        ((1 <<< pop (g &&& a)) - 1) <<< (pop g - pop (g &&& a)) := by
      rcases hc g List.mem_cons_self with h1 | h0
      · rw [h1, Nat.sub_self, Nat.shiftLeft_zero]
        rw [readMask_const_true a _ (fun i hi => by
          have hgi := (List.mem_filter.mp hi).2
          have := congrArg (fun n => n.testBit i.val) h1
          simp only [Nat.testBit_and, hgi, Bool.true_and] at this; exact this),
          groupList_len g hglt]
      · rw [h0, show pop 0 = 0 by decide]
        simp only [Nat.shiftLeft_zero, Nat.sub_self, Nat.zero_shiftLeft]
        exact readMask_const_false a _ (fun i hi => by
          have hgi := (List.mem_filter.mp hi).2
          have := congrArg (fun n => n.testBit i.val) h0
          simp only [Nat.testBit_and, hgi, Bool.true_and, Nat.zero_testBit] at this; exact this)
    rw [hval, Nat.or_comm]

private theorem readMask_refine_self {c : Nat} {groups : List Nat}
    (hlt : ∀ g ∈ groups, g < 4096) :
    readMask c (orderFromGroups (refineRows groups c)) = groupMask c groups := by
  induction groups with
  | nil => simp [refineRows, orderFromGroups, readMask, groupMask]
  | cons g gs ih =>
    have hglt : g < 4096 := hlt g List.mem_cons_self
    have hgslt : ∀ g' ∈ gs, g' < 4096 := fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')
    have hpiece : refineRows (g :: gs) c =
        ((if (g &&& c) == 0 then [] else [g &&& c]) ++
         (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])) ++ refineRows gs c := by
      simp [refineRows]
    have hord : orderFromGroups (refineRows (g :: gs) c) =
        orderFromGroups (refineRows gs c) ++
        orderFromGroups ((if (g &&& c) == 0 then [] else [g &&& c]) ++
         (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])) := by
      rw [hpiece]; simp [orderFromGroups]
    have h1lt := and_lt_4096 (c := c) hglt
    have h2lt := xor_and_lt_4096 (c := c) hglt
    have hsub_len : (orderFromGroups (refineRows gs c)).length = (gs.map pop).sum := by
      rw [orderFromGroups_len _ (refineRows_lt hgslt c), refineRows_pop_sum gs hgslt c]
    rw [hord, readMask_append, ih hgslt, hsub_len, groupMask_cons]
    have hval : readMask c (orderFromGroups ((if (g &&& c) == 0 then [] else [g &&& c]) ++
        (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)]))) =
        ((1 <<< pop (g &&& c)) - 1) <<< (pop g - pop (g &&& c)) := by
      have hpop_sum := pop_split (c := c) hglt
      have hrm_yes : readMask c (rowOrder.filter fun i => (g &&& c).testBit i.val) =
          (1 <<< pop (g &&& c)) - 1 := by
        rw [readMask_const_true c _ (fun i hi => by
          have := (List.mem_filter.mp hi).2; simp only [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2),
          groupList_len _ h1lt]
      have hrm_no : readMask c (rowOrder.filter fun i => (g ^^^ (g &&& c)).testBit i.val) = 0 :=
        readMask_const_false c _ (fun i hi => by
          have := (List.mem_filter.mp hi).2; simp only [Nat.testBit_xor, Nat.testBit_and] at this
          cases hg' : g.testBit i.val <;> cases hc' : c.testBit i.val <;> simp_all)
      have hpop0 : pop 0 = 0 := by decide
      cases h1z : (g &&& c) == 0 <;> cases h2z : (g ^^^ (g &&& c)) == 0
      · simp only [Bool.false_eq_true, if_false, orderFromGroups, List.reverse_append, List.reverse_singleton,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [readMask_append, hrm_no, hrm_yes, Nat.zero_or, groupList_len _ h2lt]
        have : pop (g ^^^ (g &&& c)) = pop g - pop (g &&& c) := by omega
        rw [this]
      · simp only [Bool.false_eq_true, if_false, if_true, List.append_nil, orderFromGroups, List.reverse_singleton,
          List.flatMap_cons, List.flatMap_nil, hrm_yes]
        have e2 := beq_iff_eq.mp h2z; rw [e2, hpop0] at hpop_sum
        have : pop g - pop (g &&& c) = 0 := by omega
        rw [this, Nat.shiftLeft_zero]
      · simp only [Bool.false_eq_true, if_true, if_false, List.nil_append, orderFromGroups, List.reverse_singleton,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, hrm_no]
        have e1 := beq_iff_eq.mp h1z; rw [e1, hpop0]; simp
      · simp only [if_true, List.append_nil, orderFromGroups, List.reverse_nil, List.flatMap_nil, readMask]
        have e1 := beq_iff_eq.mp h1z; rw [e1, hpop0]; simp
    rw [hval, Nat.or_comm]

private theorem readMask_refine_const {a c : Nat} {groups : List Nat}
    (hlt : ∀ g ∈ groups, g < 4096) (hc : ConstOn a groups) :
    readMask a (orderFromGroups (refineRows groups c)) = groupMask a groups := by
  rw [readMask_of_const (refineRows_lt hlt c) (refineRows_const_keep hc c)]
  induction groups with
  | nil => simp [refineRows, groupMask]
  | cons g gs ih =>
    have hglt := hlt g List.mem_cons_self
    have hgslt : ∀ g' ∈ gs, g' < 4096 := fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')
    have hcs : ConstOn a gs := fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')
    have hpop_sum := pop_split (c := c) hglt
    have hsum_gs := refineRows_pop_sum gs hgslt c
    have hstep_eq : groupMask a (refineRows (g :: gs) c) =
        (((groupMask a ((if (g &&& c) == 0 then [] else [g &&& c]) ++
          (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)]))) <<< (gs.map pop).sum) |||
        groupMask a (refineRows gs c)) := by
      have hr1 : refineRows (g :: gs) c =
          ((if (g &&& c) == 0 then [] else [g &&& c]) ++
           (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])) ++ refineRows gs c := rfl
      unfold groupMask
      rw [hr1, List.foldl_append, groupMask_fold_shift a (refineRows gs c), hsum_gs]
    rw [hstep_eq, ih hgslt hcs, groupMask_cons]
    have hval : groupMask a ((if (g &&& c) == 0 then [] else [g &&& c]) ++
        (if (g ^^^ (g &&& c)) == 0 then [] else [g ^^^ (g &&& c)])) =
        ((1 <<< pop (g &&& a)) - 1) <<< (pop g - pop (g &&& a)) := by
      unfold groupMask
      have hpop0 : pop 0 = 0 := by decide
      rcases hc g List.mem_cons_self with h1 | h0
      · have h1a : (g &&& c) &&& a = g &&& c := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h1
          simp only [Nat.testBit_and] at hi ⊢
          cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
        have h2a : (g ^^^ (g &&& c)) &&& a = g ^^^ (g &&& c) := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h1
          simp only [Nat.testBit_and, Nat.testBit_xor] at hi ⊢
          cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
        rw [h1, Nat.sub_self, Nat.shiftLeft_zero]
        set y := g &&& c
        set n := g ^^^ y
        change pop y + pop n = pop g at hpop_sum
        cases h1z : y == 0 <;> cases h2z : n == 0
        · simp only [Bool.false_eq_true, if_false, List.foldl_append, List.foldl_cons, List.foldl_nil,
            Nat.zero_shiftLeft, Nat.zero_or, h1a, h2a, Nat.sub_self, Nat.shiftLeft_zero]
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          by_cases hlt2 : i < pop n
          · simp [hlt2, show i < pop g by omega]
          · have hge2 : pop n ≤ i := Nat.not_lt.mp hlt2
            simp only [decide_eq_false hlt2, decide_eq_true hge2, Bool.true_and, Bool.or_false]
            exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩
        · simp only [Bool.false_eq_true, if_false, if_true, List.append_nil, List.foldl_cons, List.foldl_nil,
            Nat.zero_shiftLeft, Nat.zero_or, h1a, Nat.sub_self, Nat.shiftLeft_zero]
          have e2 := beq_iff_eq.mp h2z; rw [e2, hpop0] at hpop_sum
          rw [show pop y = pop g by omega]
        · simp only [Bool.false_eq_true, if_true, if_false, List.nil_append, List.foldl_cons, List.foldl_nil,
            Nat.zero_shiftLeft, Nat.zero_or, h2a, Nat.sub_self, Nat.shiftLeft_zero]
          have e1 := beq_iff_eq.mp h1z; rw [e1, hpop0] at hpop_sum
          rw [show pop n = pop g by omega]
        · simp only [if_true, List.append_nil, List.foldl_nil]
          have e1 := beq_iff_eq.mp h1z; have e2 := beq_iff_eq.mp h2z
          rw [e1, e2, hpop0] at hpop_sum
          rw [show pop g = 0 by omega]; rfl
      · have h1a : (g &&& c) &&& a = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h0
          simp only [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
          cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
        have h2a : (g ^^^ (g &&& c)) &&& a = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit i) h0
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
          cases hg' : g.testBit i <;> cases ha' : a.testBit i <;> cases c.testBit i <;> simp_all
        rw [h0, hpop0]; simp only [Nat.shiftLeft_zero, Nat.sub_self, Nat.zero_shiftLeft]
        cases h1z : (g &&& c) == 0 <;> cases h2z : (g ^^^ (g &&& c)) == 0 <;>
          simp [h1a, h2a, hpop0]
    rw [hval]

private theorem lex_append_left {x y : List Nat} (p : List Nat)
    (h : List.Lex (· < ·) x y) : List.Lex (· < ·) (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact h
  | cons a l ih => exact .cons ih

private theorem searchBetter_sound {bs : List Nat} (hbs : ∀ x ∈ bs, x < 4096)
    {pref tail rem rev groups : List Nat}
    (hsplit : bs = pref ++ tail)
    (hperm : (rev.reverse ++ rem).Perm bs)
    (hvg : ValidGroups groups)
    (hconst : ∀ x ∈ rev, ConstOn x groups)
    (hmatch : rev.reverse.map (fun a => groupMask a groups) = pref)
    (h : searchBetter tail rem groups = true) :
    ∃ (alt : List Nat) (ord : List Point), alt.Perm bs ∧ ord.Perm rowOrder ∧
      List.Lex (· < ·) (bs.map digit) ((alt.map (fun a => readMask a ord)).map digit) := by
  induction tail generalizing pref rem rev groups with
  | nil => simp [searchBetter] at h
  | cons b tail ih =>
    simp only [searchBetter, List.any_eq_true] at h
    obtain ⟨c, hc_mem, hc⟩ := h
    have hc_bs : c ∈ bs := hperm.mem_iff.mp (List.mem_append_right _ hc_mem)
    have hb_bs : b ∈ bs := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    have hc_lt : c < 4096 := hbs c hc_bs
    have hb_lt : b < 4096 := hbs b hb_bs
    split at hc
    · contradiction
    · rename_i hpop_ne
      have hpop_eq : pop c = pop b := by
        simpa [bne_iff_ne] using hpop_ne
      have hvg' : ValidGroups (refineRows groups c) := refineRows_valid hvg c
      have hconst' : ∀ x ∈ c :: rev, ConstOn x (refineRows groups c) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact refineRows_const_self groups x
        · exact refineRows_const_keep (hconst x hx) c
      have hperm' : ((c :: rev).reverse ++ rem.erase c).Perm bs := by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact (List.Perm.append_left rev.reverse (List.perm_cons_erase hc_mem).symm).trans hperm
      split at hc
      · rename_i hlt_bv
        have hbv : b < groupMask c groups := Nat.blt_eq.mp hlt_bv
        let ord := orderFromGroups (refineRows groups c)
        let alt := (c :: rev).reverse ++ rem.erase c
        have hord : ord.Perm rowOrder := orderFromGroups_perm hvg'
        refine ⟨alt, ord, hperm', hord, ?_⟩
        rw [hsplit, List.map_append, List.map_cons]
        have halt_eq : alt = rev.reverse ++ c :: rem.erase c := by
          simp [alt]
        rw [halt_eq, List.map_append, List.map_append, List.map_cons, List.map_cons]
        have hpref_eq : rev.reverse.map (fun a => readMask a ord) = pref := by
          rw [← hmatch]
          apply List.map_congr_left
          intro x hx
          exact readMask_refine_const hvg.1 (hconst x (List.mem_reverse.mp hx))
        rw [hpref_eq]
        apply lex_append_left (pref.map digit)
        apply List.Lex.rel
        have hrm_c : readMask c ord = groupMask c groups := readMask_refine_self hvg.1
        have hcnt_c : count12 (readMask c ord) = count12 b := by
          have hdec := decode_readMask c hord
          have hrm_lt : readMask c ord < 4096 := by
            have := readMask_lt_pow c ord
            have hlen : ord.length = 12 := hord.length_eq.trans (by decide)
            rw [hlen] at this; exact this
          rw [count12_eq_card_decode12 hrm_lt, hdec, Finset.card_map,
              ← count12_eq_card_decode12 hc_lt, ← pop_eq_count12 c hc_lt, hpop_eq, pop_eq_count12 b hb_lt]
        unfold digit
        rw [hcnt_c, hrm_c]
        omega
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hmatch' : (c :: rev).reverse.map (fun a => groupMask a (refineRows groups c)) = pref ++ [b] := by
          rw [List.reverse_cons, List.map_append, List.map_singleton]
          have hp1 : rev.reverse.map (fun a => groupMask a (refineRows groups c)) = pref := by
            rw [← hmatch]
            apply List.map_congr_left
            intro x hx
            rw [← readMask_of_const hvg'.1 (refineRows_const_keep (hconst x (List.mem_reverse.mp hx)) c),
                readMask_refine_const hvg.1 (hconst x (List.mem_reverse.mp hx))]
          have hp2 : groupMask c (refineRows groups c) = b := by
            rw [← readMask_of_const hvg'.1 (refineRows_const_self groups c),
                readMask_refine_self hvg.1, hc.1]
          rw [hp1, hp2]
        exact ih (pref := pref ++ [b]) (rem := rem.erase c) (rev := c :: rev) (groups := refineRows groups c)
          (by simp [hsplit]) hperm' hvg' hconst' hmatch' hc.2

private theorem lex_append {x y : List Nat} (hlen : x.length = y.length)
    (h : List.Lex (· < ·) x y) (a b : List Nat) :
    List.Lex (· < ·) (x ++ a) (y ++ b) := by
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact .cons (ih (by simpa using hlen))
  | rel h => exact .rel h

private def Maximal (cs : List Nat) : Prop :=
  ∀ alt : List Nat, alt.Perm cs → ∀ ord : List Point, ord.Perm rowOrder →
    ¬ List.Lex (· < ·) (cs.map digit) ((alt.map (fun a => readMask a ord)).map digit)

private theorem maximal_prefix (cs tail : List Nat) (h : Maximal (cs ++ tail)) :
    Maximal cs := by
  intro alt hp ord ho hl
  apply h (alt ++ tail) (hp.append_right tail) ord ho
  simp only [List.map_append]
  exact lex_append (by simpa using hp.length_eq.symm) hl _ _

private theorem smaller_false {cs : List Nat} (hb : ∀ x ∈ cs, x < 4096) (h : Maximal cs) :
    smaller cs = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have hvg0 : ValidGroups [4095] := ⟨by simp, List.pairwise_singleton _ _, by simp⟩
  obtain ⟨alt, ord, hp, ho, hl⟩ :=
    searchBetter_sound hb (pref := []) (rem := cs) (rev := []) (groups := [4095])
      rfl (by simp) hvg0 (by simp) rfl hs
  exact h alt hp ord ho hl

private def checkDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | a :: as, u => (a &&& u == 0) && checkDisjoint as (a ||| u)

private def masksUnion (xs : List Nat) : Nat := xs.foldr (· ||| ·) 0

private def checkPacking (xs : List Nat) (k : Nat) (groups : List (List Nat)) : Bool :=
  (groups.length ≤ k) && groups.flatten.isPerm xs &&
    groups.all fun g => checkDisjoint g 0

private def placeMask (c : Nat) : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | u :: tail, prev =>
    let r := placeMask c tail (u :: prev)
    if c &&& u == 0 then (prev.reverse ++ (c ||| u) :: tail) :: r else r

private def packMask (k : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | c :: cs, us =>
    (placeMask c us []).any (packMask k cs) ||
    (Nat.blt us.length k && packMask k cs (c :: us))

private def canSaveThree (xs : List Nat) : Bool :=
  packMask (xs.length - 3) xs []

private def allMasks3 : List Nat := (List.range 4096).filter fun a =>
  clearBit (clearBit a) != 0 && clearBit (clearBit (clearBit a)) == 0

private def allMasks4 : List Nat := (List.range 4096).filter fun a =>
  clearBit (clearBit (clearBit a)) != 0 && clearBit (clearBit (clearBit (clearBit a))) == 0

private def masks3 : List Nat := [
  7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44,
  49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98,
  100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164,
  168, 176, 193, 194, 196, 200, 208, 224, 259, 261, 262, 265, 266, 268, 273, 274,
  276, 280, 289, 290, 292, 296, 304, 321, 322, 324, 328, 336, 352, 385, 386, 388,
  392, 400, 416, 448, 515, 517, 518, 521, 522, 524, 529, 530, 532, 536, 545, 546,
  548, 552, 560, 577, 578, 580, 584, 592, 608, 641, 642, 644, 648, 656, 672, 704,
  769, 770, 772, 776, 784, 800, 832, 896, 1027, 1029, 1030, 1033, 1034, 1036, 1041, 1042,
  1044, 1048, 1057, 1058, 1060, 1064, 1072, 1089, 1090, 1092, 1096, 1104, 1120, 1153, 1154, 1156,
  1160, 1168, 1184, 1216, 1281, 1282, 1284, 1288, 1296, 1312, 1344, 1408, 1537, 1538, 1540, 1544,
  1552, 1568, 1600, 1664, 1792, 2051, 2053, 2054, 2057, 2058, 2060, 2065, 2066, 2068, 2072, 2081,
  2082, 2084, 2088, 2096, 2113, 2114, 2116, 2120, 2128, 2144, 2177, 2178, 2180, 2184, 2192, 2208,
  2240, 2305, 2306, 2308, 2312, 2320, 2336, 2368, 2432, 2561, 2562, 2564, 2568, 2576, 2592, 2624,
  2688, 2816, 3073, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328, 3584]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem masks3_exact : masks3 = allMasks3 := by decide +kernel

private def masks4 : List Nat := [
  15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71,
  75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113,
  114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166,
  169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212,
  216, 225, 226, 228, 232, 240, 263, 267, 269, 270, 275, 277, 278, 281, 282, 284,
  291, 293, 294, 297, 298, 300, 305, 306, 308, 312, 323, 325, 326, 329, 330, 332,
  337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401,
  402, 404, 408, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480, 519, 523,
  525, 526, 531, 533, 534, 537, 538, 540, 547, 549, 550, 553, 554, 556, 561, 562,
  564, 568, 579, 581, 582, 585, 586, 588, 593, 594, 596, 600, 609, 610, 612, 616,
  624, 643, 645, 646, 649, 650, 652, 657, 658, 660, 664, 673, 674, 676, 680, 688,
  705, 706, 708, 712, 720, 736, 771, 773, 774, 777, 778, 780, 785, 786, 788, 792,
  801, 802, 804, 808, 816, 833, 834, 836, 840, 848, 864, 897, 898, 900, 904, 912,
  928, 960, 1031, 1035, 1037, 1038, 1043, 1045, 1046, 1049, 1050, 1052, 1059, 1061, 1062, 1065,
  1066, 1068, 1073, 1074, 1076, 1080, 1091, 1093, 1094, 1097, 1098, 1100, 1105, 1106, 1108, 1112,
  1121, 1122, 1124, 1128, 1136, 1155, 1157, 1158, 1161, 1162, 1164, 1169, 1170, 1172, 1176, 1185,
  1186, 1188, 1192, 1200, 1217, 1218, 1220, 1224, 1232, 1248, 1283, 1285, 1286, 1289, 1290, 1292,
  1297, 1298, 1300, 1304, 1313, 1314, 1316, 1320, 1328, 1345, 1346, 1348, 1352, 1360, 1376, 1409,
  1410, 1412, 1416, 1424, 1440, 1472, 1539, 1541, 1542, 1545, 1546, 1548, 1553, 1554, 1556, 1560,
  1569, 1570, 1572, 1576, 1584, 1601, 1602, 1604, 1608, 1616, 1632, 1665, 1666, 1668, 1672, 1680,
  1696, 1728, 1793, 1794, 1796, 1800, 1808, 1824, 1856, 1920, 2055, 2059, 2061, 2062, 2067, 2069,
  2070, 2073, 2074, 2076, 2083, 2085, 2086, 2089, 2090, 2092, 2097, 2098, 2100, 2104, 2115, 2117,
  2118, 2121, 2122, 2124, 2129, 2130, 2132, 2136, 2145, 2146, 2148, 2152, 2160, 2179, 2181, 2182,
  2185, 2186, 2188, 2193, 2194, 2196, 2200, 2209, 2210, 2212, 2216, 2224, 2241, 2242, 2244, 2248,
  2256, 2272, 2307, 2309, 2310, 2313, 2314, 2316, 2321, 2322, 2324, 2328, 2337, 2338, 2340, 2344,
  2352, 2369, 2370, 2372, 2376, 2384, 2400, 2433, 2434, 2436, 2440, 2448, 2464, 2496, 2563, 2565,
  2566, 2569, 2570, 2572, 2577, 2578, 2580, 2584, 2593, 2594, 2596, 2600, 2608, 2625, 2626, 2628,
  2632, 2640, 2656, 2689, 2690, 2692, 2696, 2704, 2720, 2752, 2817, 2818, 2820, 2824, 2832, 2848,
  2880, 2944, 3075, 3077, 3078, 3081, 3082, 3084, 3089, 3090, 3092, 3096, 3105, 3106, 3108, 3112,
  3120, 3137, 3138, 3140, 3144, 3152, 3168, 3201, 3202, 3204, 3208, 3216, 3232, 3264, 3329, 3330,
  3332, 3336, 3344, 3360, 3392, 3456, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem masks4_exact : masks4 = allMasks4 := by decide +kernel

private def allMasks2 : List Nat := (List.range 12).flatMap fun i =>
  ((List.range 12).filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def masks2 : List Nat := [3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 6, 10, 18, 34, 66, 130, 258, 514, 1026, 2050, 12, 20, 36, 68, 132, 260, 516, 1028, 2052, 24, 40, 72, 136, 264, 520, 1032, 2056, 48, 80, 144, 272, 528, 1040, 2064, 96, 160, 288, 544, 1056, 2080, 192, 320, 576, 1088, 2112, 384, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072]

private theorem masks2_exact : masks2 = allMasks2 := by decide +kernel

private def prefixBudget (cs : List Nat) : Nat := (cs.filter fun a => count12 a == 4).length

private def sameRows (p : List Nat) : Nat :=
  p.foldr (fun b eq => eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))) 2047

private def badRows (eq c : Nat) : Nat := eq &&& c &&& (2047 ^^^ (c >>> 1))

private def count4 (cs : List Nat) : Nat := (cs.filter fun a => pop a == 4).length

private theorem count4_eq_prefixBudget {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096) :
    count4 cs = prefixBudget cs := by
  unfold count4 prefixBudget
  congr 1
  induction cs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, pop_eq_count12 a (hb a List.mem_cons_self)]
    rw [ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))]

private def candidates (cs : List Nat) : List Nat :=
  let a := cs.getLastD 0
  let eq := sameRows cs
  (if cs.isEmpty then masks4
   else if pop a == 3 || count4 cs == 4 then masks3
   else masks3 ++ masks4).filter fun c =>
     badRows eq c == 0 && cs.all (fun a => clearBit (a &&& c) == 0)

private def pairs (cs : List Nat) : List Nat :=
  masks2.filter fun p => cs.all fun a => p &&& a != p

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

private def key (cs : List Nat) : Nat := cs.foldl (fun a b => 4096*a+b) 0

private def testColor (table : List (Nat × Nat)) (cs : List Nat) : Bool :=
  match table.lookup (key cs) with
  | none => false
  | some w =>
    checkColorGo12 (cs ++ pairs cs) w 0 0 0 0 0 0 0 0 0 0 0 0

private def excluded (cs : List Nat) : Bool :=
  (Nat.ble 5 cs.length && canSaveThree cs) || smaller cs

private def scan (table : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, cs => masksUnion cs != 4095 || testColor table cs
  | n + 1, cs => (candidates cs).all fun c =>
    let ds := cs ++ [c]
    excluded ds || scan table n ds

private def Packing (xs : List Nat) (k : Nat) : Prop :=
  ∃ gs : List (List Nat), gs.length ≤ k ∧ gs.flatten.Perm xs ∧
    ∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : checkDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun n hn => (Nat.and_comm m n).trans (hsplit n hn).1, hs.2⟩⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact (hsplit n hn).2

private theorem packing_of_check {xs : List Nat} {k : Nat} {gs : List (List Nat)}
    (h : checkPacking xs k gs = true) : Packing xs k := by
  simp only [checkPacking, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff,
    List.all_eq_true] at h
  exact ⟨gs, h.1.1, h.1.2, fun g hg => (disjoint_of_check g 0 (h.2 g hg)).2⟩

private theorem and_eq_zero_of_and_masksUnion {c : Nat} {g : List Nat}
    (h : c &&& masksUnion g = 0) : ∀ a ∈ g, c &&& a = 0 := by
  induction g with
  | nil => intro a ha; simp at ha
  | cons y ys ih =>
    simp only [masksUnion, List.foldr_cons, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact ih h.2 a ha

private theorem placeMask_spec {c : Nat} {gs prev : List (List Nat)} {r : List Nat}
    (hr : r ∈ placeMask c (gs.map masksUnion) (prev.map masksUnion)) :
    ∃ gs' : List (List Nat), gs'.length = prev.length + gs.length ∧
      gs'.map masksUnion = r ∧
      gs'.flatten.Perm (c :: (prev.reverse ++ gs).flatten) ∧
      ((∀ g ∈ prev, g.Pairwise (fun a b => a &&& b = 0)) →
       (∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0)) →
       ∀ g ∈ gs', g.Pairwise (fun a b => a &&& b = 0)) := by
  induction gs generalizing prev with
  | nil => simp [placeMask] at hr
  | cons g tail ih =>
    simp only [List.map_cons, placeMask] at hr
    cases h0 : (c &&& masksUnion g) == 0
    · simp only [h0, Bool.false_eq_true, if_false] at hr
      obtain ⟨gs', hlen, hmap, hperm, hpw⟩ := ih (prev := g :: prev) hr
      refine ⟨gs', by simp only [List.length_cons] at hlen ⊢; omega, hmap, ?_, ?_⟩
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hperm
        exact hperm
      · intro hp ht
        exact hpw (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact ht x List.mem_cons_self; exact hp x hx)
          (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    · simp only [h0, if_true, List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨prev.reverse ++ (c :: g) :: tail, by simp, ?_, ?_, ?_⟩
        · simp [List.map_reverse, masksUnion]
        · simp only [List.flatten_append, List.flatten_cons, List.cons_append]
          exact List.perm_middle
        · intro hp ht x hx
          simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact hp x hx
          · exact List.pairwise_cons.mpr ⟨and_eq_zero_of_and_masksUnion (beq_iff_eq.mp h0), ht g List.mem_cons_self⟩
          · exact ht x (List.mem_cons_of_mem _ hx)
      · obtain ⟨gs', hlen, hmap, hperm, hpw⟩ := ih (prev := g :: prev) hr
        refine ⟨gs', by simp only [List.length_cons] at hlen ⊢; omega, hmap, ?_, ?_⟩
        · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hperm
          exact hperm
        · intro hp ht
          exact hpw (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact ht x List.mem_cons_self; exact hp x hx)
            (fun x hx => ht x (List.mem_cons_of_mem _ hx))

private theorem packing_of_packMask_aux {rem : List Nat} {k : Nat} {gs : List (List Nat)}
    (hlen : gs.length ≤ k)
    (hpw : ∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0))
    (h : packMask k rem (gs.map masksUnion) = true) :
    Packing (rem ++ gs.flatten) k := by
  induction rem generalizing gs with
  | nil => exact ⟨gs, hlen, List.Perm.refl _, hpw⟩
  | cons c cs ih =>
    simp only [packMask, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨r, hr, hrec⟩ | ⟨hlt, hrec⟩
    · obtain ⟨gs', hlen', hmap', hperm', hpw'⟩ := placeMask_spec (prev := []) hr
      rw [← hmap'] at hrec
      obtain ⟨res, hrl, hrp, hrpw⟩ := ih (by simp only [List.length_nil, Nat.zero_add] at hlen'; omega) (hpw' (by simp) hpw) hrec
      refine ⟨res, hrl, hrp.trans ?_, hrpw⟩
      simp only [List.reverse_nil, List.nil_append] at hperm'
      exact (List.Perm.append_left cs hperm').trans List.perm_middle
    · have hmap' : ([c] :: gs).map masksUnion = c :: gs.map masksUnion := by
        simp [masksUnion]
      rw [← hmap'] at hrec
      have hlen' : ([c] :: gs).length ≤ k := by simp only [List.length_cons, List.length_map] at hlt ⊢; omega
      have hpw' : ∀ g ∈ ([c] :: gs), g.Pairwise (fun a b => a &&& b = 0) := by
        intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact List.pairwise_singleton _ _
        · exact hpw g hg
      obtain ⟨res, hrl, hrp, hrpw⟩ := ih hlen' hpw' hrec
      refine ⟨res, hrl, hrp.trans ?_, hrpw⟩
      simp only [List.flatten_cons, List.singleton_append]
      exact List.perm_middle

private theorem packing_of_search {xs : List Nat} {k : Nat}
    (h : packMask k xs [] = true) : Packing xs k := by
  have := packing_of_packMask_aux (gs := []) (Nat.zero_le k) (by simp) h
  simpa using this

private theorem packing_append {xs : List Nat} {k : Nat} (h : Packing xs k)
    (ys : List Nat) : Packing (xs ++ ys) (k + ys.length) := by
  obtain ⟨gs, hk, hp, hd⟩ := h
  refine ⟨gs ++ ys.map (fun a => [a]), by simpa using Nat.add_le_add_right hk ys.length,
    ?_, ?_⟩
  · have hy : (ys.map fun a => [a]).flatten = ys := by induction ys <;> simp [*]
    rw [List.flatten_append, hy]
    exact hp.append_right ys
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hd g h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      simp

private theorem pairwise_symmetric_mem {xs : List Nat}
    (h : xs.Pairwise (fun a b => a &&& b = 0)) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : a &&& b = 0 := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rcases List.mem_cons.mp hb with eq | hb
      · exact (hab eq.symm).elim
      · exact hc _ hb
    · rcases List.mem_cons.mp hb with eq | hb
      · subst b
        exact (Nat.and_comm _ _).trans (hc _ ha)
      · exact ih hs ha hb

private theorem packing_exists_function {xs : List Nat} {k : Nat} (h : Packing xs k) (hk0 : 0 < k) :
    ∃ col : Nat → Fin k, (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b ≠ 0 → col a ≠ col b) := by
  obtain ⟨gs, hk, hp, hd⟩ := h
  have hw (a : Nat) (ha : a ∈ xs) : ∃ i : Fin gs.length, a ∈ gs.get i := by
    have ha' : a ∈ gs.flatten := hp.mem_iff.mpr ha
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp ha'
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i, hi ▸ hag⟩
  let col (a : Nat) : Fin k :=
    if ha : a ∈ xs then ⟨(hw a ha).choose.val, (hw a ha).choose.isLt.trans_le hk⟩
    else ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro a ha b hb hab hmeet he
  have he' : (hw a ha).choose = (hw b hb).choose := by
    apply Fin.ext
    simpa [col, ha, hb] using congrArg Fin.val he
  let i := (hw a ha).choose
  have ha' : a ∈ gs.get i := (hw a ha).choose_spec
  have hb' : b ∈ gs.get i := by
    dsimp only [i]; rw [he']; exact (hw b hb).choose_spec
  have hrel := hd (gs.get i) (List.get_mem _ _)
  exact hmeet (pairwise_symmetric_mem hrel ha' hb' hab)

private def move (e : Point ≃ Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem decode_move (e : Point ≃ Point) (m : Nat) :
    decode12 (move e m) = (decode12 m).map e.toEmbedding :=
  decode12_encode12 _

private theorem move_bound (e : Point ≃ Point) (m : Nat) : move e m < 4096 :=
  encode12_lt _

private theorem move_size (e : Point ≃ Point) {m : Nat} (hm : m < 4096) :
    count12 (move e m) = count12 m := by
  have h := count12_encode12 (decode12 m)
  rw [encode12_decode12 hm] at h
  rw [move, count12_encode12, card_map, h]

private theorem move_comp (e f : Point ≃ Point) (m : Nat) :
    move f (move e m) = move (e.trans f) m := by
  unfold move
  rw [decode12_encode12, map_map]
  rfl

private theorem read_as_move {ord : List Point} (ho : ord.Perm rowOrder) (m : Nat) :
    readMask m ord = move (rowEquiv ho).symm m := by
  have hb := readMask_lt m ord
  rw [ho.length_eq] at hb
  change readMask m ord < 4096 at hb
  rw [← encode12_decode12 hb, decode_readMask m ho]
  rfl

private theorem exists_maximal_list (xs : List Nat) (hb : ∀ a ∈ xs, a < 4096) :
    ∃ cs : List Nat, ∃ p : List Nat, p.Perm xs ∧ ∃ e : Point ≃ Point,
      cs = p.map (move e) ∧ Maximal cs := by
  let S : Finset (List Nat × Equiv.Perm Point) := xs.permutations.toFinset ×ˢ univ
  let rank (z : List Nat × Equiv.Perm Point) := (z.1.map (move z.2)).map digit
  have hS : S.Nonempty := ⟨(xs, Equiv.refl Point),
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)), mem_univ _⟩⟩
  obtain ⟨⟨p, e⟩, hp, hmax⟩ := Finset.exists_max_image S rank hS
  have hp' : p.Perm xs := List.mem_permutations.mp (List.mem_toFinset.mp (mem_product.mp hp).1)
  refine ⟨p.map (move e), p, hp', e, rfl, ?_⟩
  intro alt hperm ord hord hlt
  let f := (rowEquiv hord).symm
  have he (a : Nat) (ha : a ∈ p) : move e.symm (move e a) = a := by
    rw [move_comp]
    have hh : e.trans e.symm = Equiv.refl Point := by ext x; simp
    rw [hh, move]
    simpa using encode12_decode12 (hb a (hp'.mem_iff.mp ha))
  let q := alt.map (move e.symm)
  have hpq : q.Perm p := by
    have hq := hperm.map (move e.symm)
    rw [List.map_map, show p.map (move e.symm ∘ move e) = p from
      (List.map_congr_left he).trans (List.map_id _)] at hq
    exact hq
  have hqS : (q, e.trans f) ∈ S :=
    mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hpq.trans hp')), mem_univ _⟩
  have hqmax := hmax _ hqS
  change (q.map (move (e.trans f))).map digit ≤ (p.map (move e)).map digit at hqmax
  have hh (a : Nat) (ha : a ∈ alt) : move (e.trans f) (move e.symm a) = readMask a ord := by
    rw [move_comp, read_as_move]
    have heq : e.symm.trans (e.trans f) = f := by ext x; simp [f]
    rw [heq]
  dsimp only [q] at hqmax
  have hmaps : (alt.map (move e.symm)).map (move (e.trans f)) =
      alt.map (fun a => readMask a ord) := by
    rw [List.map_map]
    exact List.map_congr_left hh
  rw [hmaps] at hqmax
  exact (not_lt_of_ge hqmax) hlt

private theorem masksUnion_bit (xs : List Nat) (j : Nat) :
    (masksUnion xs).testBit j = true ↔ ∃ a ∈ xs, a.testBit j = true := by
  induction xs with
  | nil => simp [masksUnion]
  | cons a as ih =>
    change (a ||| masksUnion as).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    aesop

private theorem masksUnion_full {xs : List Nat} (hb : ∀ a ∈ xs, a < 4096)
    (hc : ∀ i : Point, ∃ a ∈ xs, i ∈ decode12 a) : masksUnion xs = 4095 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 12
  · obtain ⟨a, ha, hai⟩ := hc ⟨j, hj⟩
    rw [(masksUnion_bit _ _).mpr ⟨a, ha, (mem_filter.mp hai).2⟩]
    exact (Nat.testBit_two_pow_sub_one (n := 12) (i := j)).trans (by simp [hj]) |>.symm
  · have h0 : (4095 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow (show 4095 < 2^j from
        (show 4095 < 2^12 by decide).trans_le (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (by omega)))
    rw [h0]
    apply Bool.eq_false_iff.mpr
    rintro h
    obtain ⟨a, ha, he⟩ := (masksUnion_bit _ _).mp h
    rw [Nat.testBit_lt_two_pow ((hb a ha).trans_le
      (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (show 12 ≤ j by omega)))] at he
    contradiction

private theorem read_identity {a : Nat} (ha : a < 4096) :
    readMask a rowOrder = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlen : rowOrder.length = 12 := by decide
  by_cases hj : j < 12
  · have hj' : j < rowOrder.length := hlen.symm ▸ hj
    rw [readMask_bit hj']
    simp [rowOrder]
  · have hpow : 2^12 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow)]
    apply Nat.testBit_lt_two_pow
    exact (by simpa only [hlen] using readMask_lt a rowOrder :
      readMask a rowOrder < 2^12).trans_le hpow

private theorem ordered_sizes {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096)
    (h : Maximal cs) : cs.Pairwise (fun a b => count12 b ≤ count12 a) := by
  have hs : ∀ alt : List Nat, alt.Perm cs →
      ¬ List.Lex (· < ·) (cs.map digit) (alt.map digit) := by
    intro alt hp hl
    apply h alt hp rowOrder (List.Perm.refl _)
    have hid : alt.map (fun x => readMask x rowOrder) = alt :=
      (List.map_congr_left (fun c hc => read_identity (hb c (hp.mem_iff.mp hc)))).trans (List.map_id _)
    rwa [hid]
  clear h
  induction cs with
  | nil => simp
  | cons a as ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) ?_⟩
    · intro b hmem
      by_contra! hn
      let alt := b :: a :: as.erase b
      have hp : alt.Perm (a :: as) :=
        (List.Perm.swap a b (as.erase b)).trans ((List.cons_perm_iff_perm_erase.mpr
          ⟨hmem, List.Perm.refl _⟩).cons a)
      apply hs alt hp
      apply List.Lex.rel
      have ha := hb a (by simp)
      have hb' := hb b (List.mem_cons_of_mem _ hmem)
      dsimp only [digit]
      omega
    · intro alt hp hl
      exact hs (a :: alt) (hp.cons a) (.cons hl)


private theorem sameRows_bit (p : List Nat) (j : Nat) :
    (sameRows p).testBit j = true ↔
      j < 11 ∧ ∀ a ∈ p, a.testBit j = a.testBit (j+1) := by
  induction p with
  | nil =>
    change (2^11-1).testBit j = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons a as ih =>
    change (sameRows as &&& (2047 ^^^ (a ^^^ (a >>> 1)))).testBit j = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 j, List.mem_cons]
    constructor
    · rintro ⟨⟨hj, ht⟩, he⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj] at he
      refine ⟨hj, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · cases ha : b.testBit j <;> cases hb : b.testBit (j+1) <;> simp_all
      · exact ht _ hb
    · rintro ⟨hj, ht⟩
      refine ⟨⟨hj, fun b hb => ht b (Or.inr hb)⟩, ?_⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, ht a (Or.inl rfl)]
      simp

private theorem rowEquiv_of_map (e : Point ≃ Point) :
    rowEquiv (Equiv.Perm.map_finRange_perm e : (rowOrder.map e).Perm rowOrder) = e := by
  apply Equiv.ext
  intro i
  change (((List.finRange 12).map e)[i.val]'(by simp [i.isLt])) = e i
  simp

private theorem encode_sum (A : Block) : encode12 A = ∑ i ∈ A, 2^i.val := by
  have he : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  rw [← Finset.sum_image (f := fun j : Nat => 2^j)
    (fun _ _ _ _ he => Fin.val_injective he), ← he]
  rw [List.sum_toFinset _ Nat.bitIndices_nodup]
  exact (Nat.sum_map_two_pow_bitIndices _).symm

private theorem move_swap_fixed (m : Nat) (hm : m < 4096) (i j : Point)
    (he : m.testBit i.val = m.testBit j.val) : move (Equiv.swap i j) m = m := by
  have hset : (decode12 m).map (Equiv.swap i j).toEmbedding = decode12 m := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    simp only [decode12, mem_filter, mem_univ, true_and]
    by_cases hi : v = i
    · subst v; simp [he]
    · by_cases hj : v = j
      · subst v; simp [hi, he]
      · simp [hi, hj]
  rw [move, hset, encode12_decode12 hm]

private theorem move_swap_increase (m : Nat) (hm : m < 4096) (i j : Point) (hij : i < j)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = false) :
    m < move (Equiv.swap i j) m := by
  let S := decode12 m
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj' : j ∉ S := by simp [S, decode12, hj]
  have hS : insert i (S.erase i) = S := insert_erase hi'
  have hf : (S.erase i).map (Equiv.swap i j).toEmbedding = S.erase i := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hvi : v = i
    · subst v; simp [hj']
    · by_cases hvj : v = j
      · subst v; simp [hvi, hj']
      · simp [hvi, hvj]
  have hswap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    rw [← hS, Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    rw [hS, hf]
  nth_rw 1 [← encode12_decode12 hm]
  change encode12 S < encode12 (S.map (Equiv.swap i j).toEmbedding)
  rw [hswap, encode_sum S, encode_sum (insert j (S.erase i)),
    Finset.sum_insert (fun hjS => hj' (mem_erase.mp hjS).2)]
  have hlhs : (∑ v ∈ S, 2^v.val) = 2^i.val + ∑ v ∈ S.erase i, 2^v.val := by
    have hsum := Finset.sum_insert (f := fun v : Point => 2^v.val) (Finset.notMem_erase i S)
    rwa [hS] at hsum
  rw [hlhs]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) hij) _

private theorem badRows_zero {p : List Nat} {c : Nat}
    (h : Maximal (p ++ [c])) (hp : ∀ a ∈ p ++ [c], a < 4096) :
    badRows (sameRows p) c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (0 : Nat).testBit j = false from Nat.zero_testBit _]
  apply Bool.eq_false_iff.mpr
  intro hbits
  rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 j] at hbits
  have hparts := (Bool.and_eq_true _ _).mp hbits
  have hflip := hparts.2
  have hparts' := (Bool.and_eq_true _ _).mp hparts.1
  obtain ⟨hj, hpre⟩ := (sameRows_bit p j).mp hparts'.1
  have hc := hparts'.2
  rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at hflip
  have hc' : c.testBit (j+1) = false := by cases he : c.testBit (j+1) <;> simp_all
  let x : Point := ⟨j, by omega⟩
  let y : Point := ⟨j+1, by omega⟩
  let e := Equiv.swap x y
  let ord := rowOrder.map e
  have ho : ord.Perm rowOrder := Equiv.Perm.map_finRange_perm e
  have hr (a : Nat) : readMask a ord = move e a := by
    rw [read_as_move ho]
    have heq : rowEquiv ho = e := rowEquiv_of_map e
    rw [heq]
    simp [e]
  have he : p.map (fun a => readMask a ord) = p :=
    (List.map_congr_left (fun a ha => (hr a).trans
      (move_swap_fixed a (hp _ (List.mem_append_left _ ha)) x y (hpre a ha)))).trans (List.map_id _)
  have hb : c < 4096 := hp c (by simp)
  have hlt : c < readMask c ord := by
    rw [hr]
    exact move_swap_increase c hb x y (by change j < j+1; omega) hc hc'
  have hsize : count12 (readMask c ord) = count12 c := (congrArg count12 (hr c)).trans (move_size e hb)
  apply h _ (List.Perm.refl _) ord ho
  simp only [List.map_append, List.map_cons, List.map_nil, he]
  have hlt' : digit c < digit (readMask c ord) := by simp [digit, hsize, hlt]
  exact List.Lex.append_left _ (List.Lex.rel hlt') (p.map digit)

private def Shape (cs : List Nat) : Prop :=
  (∀ c ∈ cs, c < 4096 ∧ (count12 c = 3 ∨ count12 c = 4)) ∧
  cs.Pairwise (fun a b => count12 (a &&& b) ≤ 1) ∧
  (∃ c ∈ cs, count12 c = 4) ∧ prefixBudget cs ≤ 4 ∧
  masksUnion cs = 4095 ∧ ¬ Packing cs 5 ∧ cs.length = 8

private theorem mask3_mem {a : Nat} (hb : a < 4096) (h : count12 a = 3) : a ∈ masks3 := by
  rw [masks3_exact]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hb, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro he
    have hz := (count12_zero_iff _).mpr he
    simp [count12_clear, h] at hz
  · apply (count12_zero_iff _).mp
    simp [count12_clear, h]

private theorem mask4_mem {a : Nat} (hb : a < 4096) (h : count12 a = 4) : a ∈ masks4 := by
  rw [masks4_exact]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hb, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro he
    have hz := (count12_zero_iff _).mpr he
    simp [count12_clear, h] at hz
  · apply (count12_zero_iff _).mp
    simp [count12_clear, h]

private theorem next_candidate (p : List Nat) (c : Nat) (t : List Nat)
    (h : Shape (p ++ c :: t)) (hm : Maximal (p ++ c :: t)) :
    c ∈ candidates p := by
  obtain ⟨hs, hl, h4, hq, _, _, _⟩ := h
  have hsort := ordered_sizes (fun a ha => (hs a ha).1) hm
  have hcs : c ∈ p ++ c :: t := by simp
  obtain ⟨hcb, hcc⟩ := hs c hcs
  unfold candidates
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rcases p with _ | ⟨a, as⟩
    · simp only [List.isEmpty_nil, if_true]
      apply mask4_mem hcb
      obtain ⟨d, hd, he⟩ := h4
      have hs' := List.pairwise_cons.mp hsort
      simp only [List.nil_append, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact he
      · have hle := hs'.1 d hd
        omega
    · simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      have ha_lt : ∀ x ∈ a :: as, x < 4096 := fun x hx => (hs x (List.mem_append_left _ hx)).1
      have hlast_mem : (a :: as).getLastD 0 ∈ a :: as := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
        exact List.getLast_mem _
      rw [pop_eq_count12 _ (ha_lt _ hlast_mem), count4_eq_prefixBudget ha_lt]
      by_cases ht : (count12 ((a :: as).getLastD 0) == 3 ||
          prefixBudget (a :: as) == 4) = true
      · rw [if_pos ht]
        have hc3 : count12 c = 3 := by
          rcases hcc with h3 | h4
          · exact h3
          simp only [Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht with hlast | hpre
          · have ha : (a :: as).getLastD 0 ∈ a :: as := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
              exact List.getLast_mem _
            have hle := (List.pairwise_append.mp hsort).2.2 _ ha _ (by simp : c ∈ c :: t)
            omega
          · have hqq : prefixBudget (a :: as ++ c :: t) =
                prefixBudget (a :: as) + 1 + prefixBudget t := by
              change ((a :: as ++ c :: t).filter fun d => count12 d == 4).length = _
              rw [List.filter_append, List.length_append]
              have hlast : ((c :: t).filter fun d => count12 d == 4).length =
                  prefixBudget t + 1 := by simp [prefixBudget, h4]
              rw [hlast]
              change prefixBudget (a :: as) + (prefixBudget t + 1) = _
              omega
            rw [hqq, hpre] at hq
            omega
        exact mask3_mem hcb hc3
      · rw [if_neg ht]
        apply List.mem_append.mpr
        rcases hcc with h3 | h4
        · exact Or.inl (mask3_mem hcb h3)
        · exact Or.inr (mask4_mem hcb h4)
  · rw [Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr ?_⟩
    · apply beq_iff_eq.mpr
      have he : (p ++ [c]) ++ t = p ++ c :: t := by simp
      exact badRows_zero (maximal_prefix _ t (he.symm ▸ hm))
        (fun a ha => (hs a (he ▸ List.mem_append_left t ha)).1)
    intro a ha
    apply (clearBit_zero_iff _).mpr
    exact (List.pairwise_append.mp hl).2.2 a ha c (by simp)

private theorem no_exclusion {p t : List Nat} (h : Shape (p ++ t)) (hm : Maximal (p ++ t)) :
    excluded p = false := by
  have hpre := maximal_prefix p t hm
  have hpb : ∀ x ∈ p, x < 4096 := fun x hx => (h.1 x (List.mem_append_left t hx)).1
  rw [excluded, smaller_false hpb hpre, Bool.or_false]
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  apply h.2.2.2.2.2.1
  have hp := packing_append (packing_of_search hc.2) t
  have he := h.2.2.2.2.2.2
  rw [List.length_append] at he
  have hk : p.length - 3 + t.length = 5 := by omega
  rwa [hk] at hp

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

private def Colored (xs : List Nat) : Prop :=
  ∃ col : Nat → Fin 12, ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b ≠ 0 → col a ≠ col b

private theorem checked_colors {xs : List Nat} {code : Nat}
    (hc : checkColorGo12 xs code 0 0 0 0 0 0 0 0 0 0 0 0 = true) : Colored xs := by
  have hspec := (checkColorGo12_spec xs code 0 0 0 0 0 0 0 0 0 0 0 0 hc).2
  refine ⟨fun a => colorOf12 code (xs.idxOf a), ?_⟩
  intro a ha b hb hab hmeet he
  let i := xs.idxOf a
  let j := xs.idxOf b
  have hi : i < xs.length := List.idxOf_lt_length_iff.mpr ha
  have hj : j < xs.length := List.idxOf_lt_length_iff.mpr hb
  have hgi : xs[i] = a := List.getElem_idxOf hi
  have hgj : xs[j] = b := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h
    exact hab (hgi.symm.trans ((show xs[i] = xs[j] by congr).trans hgj))
  apply hmeet
  rcases lt_or_gt_of_ne hij with hltij | hgtij
  · rw [← hgi, ← hgj]
    exact hspec i j hi hj hltij he
  · rw [Nat.and_comm, ← hgi, ← hgj]
    exact hspec j i hj hi hgtij he.symm

private theorem testColor_sound {tab : List (Nat × Nat)} {cs : List Nat}
    (h : testColor tab cs = true) : Colored (cs ++ pairs cs) := by
  unfold testColor at h
  split at h
  · contradiction
  · exact checked_colors h

private theorem scan_sound {tab : List (Nat × Nat)} {n : Nat} {p t : List Nat}
    (ht : t.length = n) (h : Shape (p ++ t)) (hm : Maximal (p ++ t))
    (hs : scan tab n p = true) : Colored ((p ++ t) ++ pairs (p ++ t)) := by
  induction t generalizing p n with
  | nil =>
    rw [List.append_nil] at h ⊢
    subst n
    change (masksUnion p != 4095 || testColor tab p) = true at hs
    have ht : testColor tab p = true := by simpa [h.2.2.2.2.1] using hs
    exact testColor_sound ht
  | cons c t ih =>
    subst n
    simp only [List.length_cons, scan, List.all_eq_true] at hs
    have hstep := hs c (next_candidate p c t h hm)
    have he : (p ++ [c]) ++ t = p ++ c :: t := by simp
    have hshape : Shape ((p ++ [c]) ++ t) := he.symm ▸ h
    have hmax : Maximal ((p ++ [c]) ++ t) := he.symm ▸ hm
    rw [no_exclusion hshape hmax, Bool.false_or] at hstep
    rw [← he]
    exact ih rfl hshape hmax hstep

private def checkRoots (roots : List (List Nat)) : Nat → List Nat → Bool
  | 0, p => roots.contains p
  | n+1, p => (candidates p).all fun c => excluded (p ++ [c]) || checkRoots roots n (p ++ [c])

private theorem scan_from_roots {roots : List (List Nat)} {n : Nat} {p t : List Nat}
    (ht : n ≤ t.length) (h : Shape (p ++ t)) (hm : Maximal (p ++ t))
    (hs : checkRoots roots n p = true)
    (hc : ∀ r ∈ roots, ∃ tab, scan tab (8 - r.length) r = true) :
    Colored ((p ++ t) ++ pairs (p ++ t)) := by
  induction n generalizing p t with
  | zero =>
    have hp : p ∈ roots := List.contains_iff_mem.mp hs
    obtain ⟨tab, htab⟩ := hc p hp
    have hlen := h.2.2.2.2.2.2
    simp only [List.length_append] at hlen
    exact scan_sound (by omega) h hm htab
  | succ n ih =>
    cases t with
    | nil => simp at ht
    | cons c t =>
      simp only [checkRoots, List.all_eq_true] at hs
      have hstep := hs c (next_candidate p c t h hm)
      have he : (p ++ [c]) ++ t = p ++ c :: t := by simp
      have hshape : Shape ((p ++ [c]) ++ t) := he.symm ▸ h
      have hmax : Maximal ((p ++ [c]) ++ t) := he.symm ▸ hm
      rw [no_exclusion hshape hmax, Bool.false_or] at hstep
      rw [← he]
      exact ih (by simpa using ht) hshape hmax hstep

private def family (K : Space) : Space :=
  K ∪ ((univ : Finset Point).powersetCard 2).filter fun p => ∀ a ∈ K, ¬ p ⊆ a

private theorem mem_family {K : Space} {a : Block} :
    a ∈ family K ↔ a ∈ K ∨ a.card = 2 ∧ ∀ b ∈ K, ¬ a ⊆ b := by
  simp [family, and_assoc]

private theorem decode_injective_bounded {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h : decode12 a = decode12 b) : a = b := by
  simpa [encode12_decode12 ha, encode12_decode12 hb] using congrArg encode12 h

private theorem mem_state {xs : List Nat} {a : Block} :
    a ∈ stateOf12 xs ↔ ∃ m ∈ xs, decode12 m = a := by
  simp [stateOf12]

private theorem mem_masks2 {p : Nat} :
    p ∈ masks2 ↔ ∃ i j : Point, i < j ∧ p = encode12 {i, j} := by
  rw [masks2_exact]
  simp only [allMasks2, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    have h : (⟨i, hi⟩ : Point) < ⟨j, hj⟩ := hij
    exact ⟨_, _, h, (encode12_pair _ _ (ne_of_lt h)).symm⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i.val, i.isLt, j.val, ⟨j.isLt, hij⟩, (encode12_pair _ _ (ne_of_lt hij)).symm⟩

private theorem family_eq_state {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096) :
    family (stateOf12 cs) = stateOf12 (cs ++ pairs cs) := by
  ext a
  simp only [mem_family, mem_state, List.mem_append]
  rw [show (∃ m, (m ∈ cs ∨ m ∈ pairs cs) ∧ decode12 m = a) ↔
      (∃ m ∈ cs, decode12 m = a) ∨ ∃ m ∈ pairs cs, decode12 m = a by
      aesop]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨ha2, ha⟩
    refine ⟨encode12 a, List.mem_filter.mpr ⟨?_, List.all_eq_true.mpr ?_⟩, decode12_encode12 _⟩
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp ha2
      rcases lt_or_gt_of_ne hij with h | h
      · exact mem_masks2.mpr ⟨i, j, h, rfl⟩
      · exact mem_masks2.mpr ⟨j, i, h, by rw [pair_comm]⟩
    · intro m hm
      simp only [bne_iff_ne]
      rw [← encode12_decode12 (hb m hm), ← encode12_inter]
      rw [ne_eq, encode12_injective.eq_iff]
      exact fun hh => ha _ ⟨_, hm, rfl⟩ (inter_eq_left.mp hh)
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm2, hfree⟩ := List.mem_filter.mp hm
    obtain ⟨i, j, hij, he⟩ := mem_masks2.mp hm2
    refine ⟨by simp [he, decode12_encode12, card_pair (ne_of_lt hij)], ?_⟩
    rintro b ⟨k, hk, rfl⟩ hsub
    have ht := List.all_eq_true.mp hfree k hk
    simp only [bne_iff_ne] at ht
    apply ht
    rw [← encode12_decode12 (hb k hk), he, ← encode12_inter, inter_eq_left.mpr]
    simpa [he, decode12_encode12] using hsub

private theorem state_bound {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096) :
    ∀ a ∈ cs ++ pairs cs, a < 4096 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hb a ha
  · obtain ⟨i, j, _, rfl⟩ := mem_masks2.mp (List.mem_filter.mp ha).1
    exact encode12_lt _

private abbrev Good (L : Space) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private theorem colorFamily {cs : List Nat} (hb : ∀ a ∈ cs, a < 4096)
    (h : Colored (cs ++ pairs cs)) : Good (family (stateOf12 cs)) := by
  rw [family_eq_state hb]
  obtain ⟨g, hg⟩ := h
  refine ⟨fun a => g (encode12 a.val), ?_⟩
  intro a b hne hmeet
  have hin (v : stateOf12 (cs ++ pairs cs)) : encode12 v.val ∈ cs ++ pairs cs := by
    obtain ⟨k, hk, hkv⟩ := mem_state.mp v.property
    rw [← hkv, encode12_decode12 (state_bound hb k hk)]
    exact hk
  exact hg _ (hin a) _ (hin b)
    (fun he => hne (Subtype.ext (encode12_injective he)))
    ((inter12_nonzero_iff _ _).mpr hmeet)

private theorem map_family {K : Space} (e : Point ≃ Point) :
    (family K).image (Finset.map e.toEmbedding) =
      family (K.image (Finset.map e.toEmbedding)) := by
  ext a
  obtain ⟨b, rfl⟩ := (Equiv.finsetCongr e).surjective a
  have hf (S : Space) (b : Block) : b.map e.toEmbedding ∈ S.image (Finset.map e.toEmbedding) ↔ b ∈ S := by
    constructor
    · rintro h
      obtain ⟨x, hx, hh⟩ := mem_image.mp h
      exact (Finset.map_injective _ hh) ▸ hx
    · exact mem_image_of_mem _
  change b.map e.toEmbedding ∈ (family K).image _ ↔ _
  rw [hf, mem_family, mem_family]
  change (b ∈ K ∨ b.card = 2 ∧ ∀ a ∈ K, ¬ b ⊆ a) ↔
    (b.map e.toEmbedding ∈ K.image _ ∨ (b.map e.toEmbedding).card = 2 ∧
      ∀ a ∈ K.image _, ¬ b.map e.toEmbedding ⊆ a)
  rw [hf, card_map]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro h a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact fun hh => h _ hx ((Finset.map_subset_map).mp hh)
  · intro h a ha hh
    exact h _ (mem_image_of_mem _ ha) ((Finset.map_subset_map).mpr hh)

private theorem pullback_good {L : Space} {e : Point ≃ Point}
    (h : Good (L.image (Finset.map e.toEmbedding))) : Good L := by
  obtain ⟨c, hc⟩ := h
  let emb (a : L) : L.image (Finset.map e.toEmbedding) :=
    ⟨a.val.map e.toEmbedding, mem_image_of_mem _ a.property⟩
  refine ⟨c ∘ emb, ?_⟩
  intro a b hab hmeet
  apply hc
  · intro he
    exact hab (Subtype.ext (Finset.map_injective _
      (congrArg (fun x : L.image (Finset.map e.toEmbedding) => x.val) he)))
  · obtain ⟨v, hv⟩ := hmeet
    exact ⟨e v, mem_inter.mpr ⟨mem_map.mpr ⟨v, (mem_inter.mp hv).1, rfl⟩,
      mem_map.mpr ⟨v, (mem_inter.mp hv).2, rfl⟩⟩⟩

private theorem budget_eq (cs : List Nat)
    (h : ∀ c ∈ cs, count12 c = 3 ∨ count12 c = 4) :
    (cs.map fun c => (count12 c).choose 2 - 1).sum =
      2 * cs.length + 3 * prefixBudget cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have htail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rcases h c List.mem_cons_self with he | he <;>
      simp only [prefixBudget, List.filter_cons, List.length_cons, he, List.map_cons,
        List.sum_cons, show (3 : Nat).choose 2 - 1 = 2 by decide,
        show (4 : Nat).choose 2 - 1 = 5 by decide] at htail ⊢
    · simp only [show ((3 : Nat) == 4) = false by decide,
        Bool.false_eq_true, if_false]
      omega
    · simp only [show ((4 : Nat) == 4) = true by decide, if_true, List.length_cons]
      omega

private theorem sum_perm {xs ys : List Nat} (hp : xs.Perm ys) (f : Nat → Nat) :
    (xs.map f).sum = (ys.map f).sum :=
  (hp.map f).sum_eq

private theorem state_move_perm {cs ps : List Nat} (e : Point ≃ Point)
    (hp : ps.Perm cs) :
    stateOf12 (ps.map (move e)) = (stateOf12 cs).image (Finset.map e.toEmbedding) := by
  ext a
  simp only [mem_state, List.mem_map, mem_image]
  constructor
  · rintro ⟨m, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨decode12 x, ⟨x, hp.mem_iff.mp hx, rfl⟩, (decode_move _ _).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨move e x, ⟨x, hp.mem_iff.mpr hx, rfl⟩, decode_move _ _⟩

private theorem intersection_move (e : Point ≃ Point) (a b : Nat) :
    count12 (move e a &&& move e b) = (decode12 a ∩ decode12 b).card := by
  simp only [move, ← encode12_inter, count12_encode12, ← map_inter, card_map]

private def roots1 : List (List Nat) := [
  [3840, 2272, 1176, 582, 2065],
  [3840, 2272, 1176, 582, 273],
  [3840, 2272, 1176, 582, 1029],
  [3840, 2272, 1176, 582, 21],
  [3840, 2272, 1176, 519, 592],
  [3840, 2272, 1176, 519, 336],
  [3840, 2272, 1176, 519, 388],
  [3840, 2272, 1176, 519, 324],
  [3840, 2272, 1176, 580, 7],
  [3840, 2272, 1176, 2068, 592],
  [3840, 2272, 1176, 2068, 584],
  [3840, 2272, 1176, 2068, 1092],
  [3840, 2272, 1176, 2068, 580],
  [3840, 2272, 1176, 2068, 524],
  [3840, 2272, 1176, 2068, 1090],
  [3840, 2272, 1176, 2068, 578],
  [3840, 2272, 1176, 2068, 530],
  [3840, 2272, 1176, 2054, 529],
  [3840, 2272, 1176, 2054, 1029],
  [3840, 2272, 1176, 2054, 517],
  [3840, 2272, 1176, 2054, 21],
  [3840, 2272, 1176, 518, 261],
  [3840, 2272, 1176, 518, 69],
  [3840, 2272, 2076, 1154, 1041],
  [3840, 2272, 2076, 1154, 529],
  [3840, 2272, 2076, 1154, 515],
  [3840, 2272, 2076, 1154, 19],
  [3840, 2272, 2076, 2051, 1168],
  [3840, 2272, 2076, 2051, 1154],
  [3840, 2272, 1052, 147, 584],
  [3840, 2272, 1052, 147, 2058],
  [3840, 2272, 1052, 656, 392],
  [3840, 2272, 1052, 656, 584],
  [3840, 2272, 1052, 656, 328],
  [3840, 2272, 1052, 656, 386],
  [3840, 2272, 1052, 656, 578],
  [3840, 2272, 1052, 656, 322],
  [3840, 2272, 1052, 656, 138],
  [3840, 2272, 1052, 656, 74],
  [3840, 2272, 1052, 656, 515],
  [3840, 2272, 1052, 656, 259],
  [3840, 2272, 1052, 656, 131],
  [3840, 2272, 1168, 1036, 522],
  [3840, 2272, 1168, 1036, 138],
  [3840, 2272, 1168, 1036, 74],
  [3840, 2272, 1168, 1036, 26],
  [3840, 2272, 1168, 1036, 1027],
  [3840, 2272, 1168, 1036, 515],
  [3840, 2272, 1168, 1036, 131],
  [3840, 2272, 1168, 1036, 67],
  [3840, 2272, 1168, 1036, 19],
  [3840, 2272, 1168, 1036, 11],
  [3840, 2272, 2072, 1168, 592],
  [3840, 2272, 2072, 1168, 14],
  [3840, 2272, 2072, 1168, 7],
  [3840, 2272, 2072, 1156, 580],
  [3840, 2272, 2072, 1156, 532],
  [3840, 2272, 2072, 1156, 1090],
  [3840, 2272, 2072, 1156, 578],
  [3840, 2272, 2072, 1156, 1042],
  [3840, 2272, 2072, 1156, 530],
  [3840, 2272, 2072, 1156, 518],
  [3840, 2272, 2072, 1156, 22],
  [3840, 240, 2184, 2116, 1154],
  [3840, 240, 2184, 2116, 2082],
  [3840, 240, 2184, 2116, 1058],
  [3840, 240, 2184, 2116, 1034],
  [3840, 240, 2184, 2116, 42],
  [3840, 240, 2184, 2116, 134],
  [3840, 240, 2184, 2116, 14],
  [3840, 240, 2184, 2116, 2051],
  [3840, 240, 2184, 2116, 1027],
  [3840, 240, 2184, 2116, 131],
  [3840, 240, 2184, 2054, 1029],
  [3840, 240, 2184, 2054, 133],
  [3840, 240, 2184, 2054, 69],
  [3840, 240, 2184, 2054, 13],
  [3840, 240, 2184, 1030, 517],
  [3840, 240, 2184, 1030, 69],
  [3840, 240, 2060, 1034, 518],
  [3840, 240, 2060, 1034, 134],
  [3840, 240, 2060, 1034, 521],
  [3840, 240, 2060, 1034, 137],
  [3840, 2240, 1184, 88, 7],
  [3840, 2240, 1184, 28, 19],
  [3840, 2240, 2096, 1184, 656],
  [3840, 2240, 2096, 1184, 1104],
  [3840, 2240, 2096, 1184, 592],
  [3840, 2240, 2096, 1184, 648],
  [3840, 2240, 2096, 1184, 1096],
  [3840, 2240, 2096, 1184, 584],
  [3840, 2240, 2096, 1184, 152],
  [3840, 2240, 2096, 1184, 88],
  [3840, 2240, 2096, 1160, 1060],
  [3840, 2240, 2096, 1160, 548],
  [3840, 2240, 2096, 1160, 164],
  [3840, 2240, 2096, 1160, 100],
  [3840, 2240, 2096, 1160, 524],
  [3840, 2240, 2096, 1160, 76],
  [3840, 2240, 2096, 1160, 44],
  [3840, 2240, 2096, 1160, 1030],
  [3840, 2240, 2096, 1160, 518],
  [3840, 2240, 2096, 1160, 134],
  [3840, 2240, 176, 44, 26],
  [3840, 2240, 176, 44, 35],
  [3840, 2240, 56, 38, 21],
  [3840, 224, 152, 84, 44],
  [3840, 224, 152, 84, 42],
  [3840, 224, 152, 84, 35],
  [3840, 224, 152, 134, 84],
  [3840, 224, 152, 134, 81]
]

private def roots2 : List (List Nat) := [
  [3840, 2272, 1176, 596, 2060],
  [3840, 2272, 1176, 596, 290],
  [3840, 2272, 1176, 582, 2068],
  [3840, 2272, 1176, 582, 276],
  [3840, 2272, 1176, 582, 1089],
  [3840, 2272, 1176, 582, 1057],
  [3840, 2272, 1176, 582, 289],
  [3840, 2272, 2076, 1170, 1096],
  [3840, 2272, 2076, 1170, 584],
  [3840, 2272, 2076, 1170, 578],
  [3840, 2272, 2076, 1170, 1089],
  [3840, 2272, 2076, 1170, 577],
  [3840, 2272, 2076, 1170, 2051],
  [3840, 2272, 2076, 1170, 515],
  [3840, 2272, 2076, 1168, 1096],
  [3840, 2272, 2076, 1168, 584],
  [3840, 2272, 2076, 1168, 1090],
  [3840, 2272, 2076, 1168, 578],
  [3840, 2272, 2076, 1168, 1027],
  [3840, 2272, 2076, 1168, 515],
  [3840, 2272, 2076, 1154, 578],
  [3840, 2272, 2076, 1154, 530],
  [3840, 2272, 2076, 1154, 1089],
  [3840, 2272, 2076, 1154, 577],
  [3840, 2272, 1052, 642, 81],
  [3840, 2272, 1052, 642, 259],
  [3840, 2272, 1052, 642, 67],
  [3840, 2272, 1052, 642, 19],
  [3840, 2272, 1168, 592, 304],
  [3840, 2272, 1168, 592, 296],
  [3840, 2272, 1168, 592, 280],
  [3840, 2272, 1168, 592, 268],
  [3840, 2272, 1168, 592, 28],
  [3840, 2272, 1168, 592, 14],
  [3840, 2272, 1168, 1096, 560],
  [3840, 2272, 1168, 1096, 1030],
  [3840, 2272, 1168, 1096, 518],
  [3840, 2272, 1168, 1096, 134],
  [3840, 2272, 1168, 1096, 38],
  [3840, 2272, 1168, 1096, 22],
  [3840, 2272, 1168, 1096, 7],
  [3840, 2272, 1168, 584, 280],
  [3840, 2272, 1168, 584, 292],
  [3840, 2272, 1168, 584, 276],
  [3840, 2272, 1168, 584, 28],
  [3840, 2272, 1048, 148, 14],
  [3840, 2272, 1048, 148, 19],
  [3840, 2272, 1048, 1030, 532],
  [3840, 2272, 1048, 1030, 148],
  [3840, 2272, 1048, 1030, 529],
  [3840, 2272, 1048, 1030, 145],
  [3840, 2272, 1048, 1030, 21],
  [3840, 2272, 1048, 134, 21],
  [3840, 2272, 1048, 22, 13],
  [3840, 240, 15, 2184, 2116],
  [3840, 240, 2184, 2116, 35],
  [3840, 240, 2184, 2116, 11],
  [3840, 240, 2184, 1092, 524],
  [3840, 240, 2184, 1092, 522],
  [3840, 240, 2184, 1036, 522],
  [3840, 240, 2184, 1036, 74],
  [3840, 240, 2184, 1036, 518],
  [3840, 240, 2184, 1036, 70],
  [3840, 240, 2184, 1036, 1027],
  [3840, 240, 2184, 1036, 515],
  [3840, 2240, 1184, 656, 112],
  [3840, 2240, 1184, 656, 392],
  [3840, 2240, 1184, 656, 328],
  [3840, 2240, 1184, 656, 104],
  [3840, 2240, 1184, 656, 268],
  [3840, 2240, 1184, 656, 140],
  [3840, 2240, 1184, 656, 76],
  [3840, 2240, 1184, 656, 14],
  [3840, 2240, 1184, 592, 304],
  [3840, 2240, 1184, 592, 296],
  [3840, 2240, 1184, 536, 100],
  [3840, 2240, 1184, 536, 276],
  [3840, 2240, 1184, 536, 148],
  [3840, 2240, 1184, 536, 84],
  [3840, 2240, 1184, 536, 262],
  [3840, 2240, 1184, 536, 134],
  [3840, 2240, 1184, 536, 70],
  [3840, 2240, 1184, 536, 22],
  [3840, 2240, 1184, 536, 7],
  [3840, 2240, 1184, 152, 112],
  [3840, 2240, 1184, 152, 100],
  [3840, 2240, 1184, 152, 84],
  [3840, 2240, 1184, 152, 134],
  [3840, 2240, 1184, 152, 70],
  [3840, 2240, 1184, 152, 22],
  [3840, 2240, 1184, 152, 7],
  [3840, 2240, 1184, 88, 52],
  [3840, 2240, 1184, 88, 70],
  [3840, 2240, 1184, 88, 38],
  [3840, 2240, 1184, 88, 22],
  [3840, 2240, 2096, 168, 14],
  [3840, 2240, 2096, 168, 7],
  [3840, 2240, 2096, 2060, 1184],
  [3840, 2240, 2096, 2060, 168],
  [3840, 2240, 2096, 2060, 1154],
  [3840, 2240, 2096, 2060, 162],
  [3840, 2240, 2096, 2060, 2051],
  [3840, 2240, 2096, 2060, 1027],
  [3840, 2240, 2096, 2060, 131],
  [3840, 2240, 2096, 1036, 168],
  [3840, 2240, 2096, 1036, 162],
  [3840, 2240, 2096, 1036, 522],
  [3840, 2240, 2096, 1036, 138],
  [3840, 2240, 2096, 1036, 1027],
  [3840, 2240, 2096, 1036, 515],
  [3840, 2240, 2096, 1036, 131],
  [3840, 2240, 2096, 1036, 11],
  [3840, 2240, 2096, 140, 74],
  [3840, 2240, 2096, 140, 42],
  [3840, 2240, 2096, 140, 131]
]

private def roots3 : List (List Nat) := [
  [3840, 2272, 1176, 596, 2066],
  [3840, 2272, 1176, 596, 2058],
  [3840, 2272, 1176, 596, 2051],
  [3840, 2272, 1176, 596, 259],
  [3840, 2272, 1176, 582, 304],
  [3840, 2272, 1176, 519, 2068],
  [3840, 2272, 1176, 519, 84],
  [3840, 2272, 1176, 592, 552],
  [3840, 2272, 1176, 592, 296],
  [3840, 2272, 1176, 592, 548],
  [3840, 2272, 1176, 592, 292],
  [3840, 2272, 1176, 592, 518],
  [3840, 2272, 1176, 592, 262],
  [3840, 2272, 1176, 592, 7],
  [3840, 2272, 1176, 580, 292],
  [3840, 2272, 1176, 2068, 2058],
  [3840, 2272, 1176, 2068, 522],
  [3840, 2272, 1176, 2068, 1030],
  [3840, 2272, 1176, 2068, 518],
  [3840, 2272, 1176, 2068, 14],
  [3840, 2272, 1052, 656, 67],
  [3840, 2272, 1052, 642, 322],
  [3840, 2272, 1052, 642, 274],
  [3840, 2272, 1052, 642, 82],
  [3840, 2272, 1052, 642, 385],
  [3840, 2272, 1052, 642, 577],
  [3840, 2272, 1052, 642, 321],
  [3840, 2272, 1052, 642, 529],
  [3840, 2272, 1052, 642, 273],
  [3840, 2272, 1052, 642, 145],
  [3840, 2272, 1052, 2066, 656],
  [3840, 2272, 1052, 2066, 648],
  [3840, 2272, 1052, 2066, 1154],
  [3840, 2272, 1052, 2066, 642],
  [3840, 2272, 1052, 2066, 522],
  [3840, 2272, 1052, 2066, 138],
  [3840, 2272, 1052, 2066, 1153],
  [3840, 2272, 1052, 2066, 641],
  [3840, 2272, 1052, 2066, 529],
  [3840, 2272, 1052, 2066, 145],
  [3840, 2272, 1052, 2051, 656],
  [3840, 2272, 1052, 2051, 642],
  [3840, 2272, 1052, 2051, 530],
  [3840, 2272, 1052, 2051, 146],
  [3840, 2272, 30, 1168, 592],
  [3840, 2272, 30, 1168, 1096],
  [3840, 2272, 30, 1168, 584],
  [3840, 2272, 30, 1168, 1089],
  [3840, 2272, 30, 1168, 577],
  [3840, 2272, 30, 1168, 529],
  [3840, 2272, 1168, 536, 22],
  [3840, 2272, 1168, 536, 14],
  [3840, 2272, 1168, 536, 7],
  [3840, 2272, 1168, 1036, 592],
  [3840, 2272, 1168, 1036, 584],
  [3840, 2272, 1168, 1036, 536],
  [3840, 2272, 1168, 1036, 88],
  [3840, 2272, 1168, 1036, 578],
  [3840, 2272, 1168, 1036, 530],
  [3840, 2272, 1168, 1036, 82],
  [3840, 2272, 1168, 524, 266],
  [3840, 2272, 1168, 524, 74],
  [3840, 2272, 1168, 524, 26],
  [3840, 2272, 1168, 524, 515],
  [3840, 2272, 1168, 524, 259],
  [3840, 2272, 1168, 524, 67],
  [3840, 2272, 1168, 524, 19],
  [3840, 2272, 1168, 524, 11],
  [3840, 2272, 1168, 28, 19],
  [3840, 2272, 1168, 28, 11],
  [3840, 2272, 2072, 1044, 138],
  [3840, 2272, 2072, 1044, 518],
  [3840, 2272, 2072, 1044, 134],
  [3840, 2272, 2072, 1044, 14],
  [3840, 2272, 2072, 1044, 1027],
  [3840, 2272, 2072, 1044, 515],
  [3840, 2272, 2072, 1044, 131],
  [3840, 2272, 2072, 1044, 19],
  [3840, 2272, 2072, 1044, 11],
  [3840, 2272, 2072, 1044, 7],
  [3840, 2272, 2072, 2054, 1168],
  [3840, 2272, 2072, 2054, 1044],
  [3840, 2272, 2072, 2054, 1153],
  [3840, 2272, 2072, 2054, 1041],
  [3840, 2272, 2072, 2054, 21],
  [3840, 2272, 2072, 1030, 517],
  [3840, 2272, 2072, 1030, 133],
  [3840, 2272, 2072, 1030, 21],
  [3840, 2272, 2072, 22, 13],
  [3840, 2272, 1048, 532, 268],
  [3840, 240, 2184, 1096, 552],
  [3840, 240, 2184, 1096, 548],
  [3840, 240, 2184, 1096, 524],
  [3840, 240, 2184, 1096, 518],
  [3840, 240, 2184, 1096, 14],
  [3840, 240, 2184, 1096, 7],
  [3840, 240, 2184, 2116, 1064],
  [3840, 240, 2184, 2116, 1156],
  [3840, 240, 2184, 2116, 1036],
  [3840, 240, 2184, 2116, 44],
  [3840, 240, 2184, 1036, 67],
  [3840, 240, 2184, 1036, 11],
  [3840, 240, 2184, 1036, 7],
  [3840, 240, 2184, 2054, 1096],
  [3840, 240, 2184, 2054, 1092],
  [3840, 240, 2184, 2054, 1036],
  [3840, 240, 2184, 2054, 76],
  [3840, 240, 2184, 2054, 1089],
  [3840, 240, 2184, 2054, 1033],
  [3840, 240, 2184, 2054, 73],
  [3840, 2240, 2096, 1160, 70],
  [3840, 2240, 2096, 1160, 38],
  [3840, 2240, 2096, 1160, 14],
  [3840, 2240, 2096, 1160, 7],
  [3840, 2240, 2096, 168, 88],
  [3840, 2240, 2096, 168, 148],
  [3840, 2240, 2096, 168, 84],
  [3840, 2240, 2096, 168, 76],
  [3840, 2240, 2096, 168, 134],
  [3840, 2240, 2096, 168, 70],
  [3840, 2240, 2096, 140, 67],
  [3840, 2240, 2096, 140, 35],
  [3840, 2240, 2096, 140, 11],
  [3840, 2240, 1072, 168, 88],
  [3840, 2240, 1072, 168, 148],
  [3840, 2240, 1072, 168, 76],
  [3840, 2240, 1072, 168, 134],
  [3840, 2240, 1072, 140, 74],
  [3840, 2240, 1072, 140, 42],
  [3840, 2240, 1072, 140, 131],
  [3840, 2240, 176, 104, 28],
  [3840, 2240, 176, 104, 38],
  [3840, 2240, 176, 104, 22],
  [3840, 2240, 176, 104, 7],
  [3840, 2240, 176, 140, 104],
  [3840, 2240, 176, 140, 98],
  [3840, 2240, 176, 140, 42],
  [3840, 2240, 176, 140, 131],
  [3840, 2240, 176, 140, 67],
  [3840, 2240, 176, 140, 35]
]

private def roots4 : List (List Nat) := [
  [3840, 2272, 1176, 596, 296],
  [3840, 2272, 1176, 582, 1060],
  [3840, 2272, 1176, 580, 276],
  [3840, 2272, 1176, 580, 546],
  [3840, 2272, 1176, 580, 290],
  [3840, 2272, 1176, 580, 530],
  [3840, 2272, 1176, 580, 274],
  [3840, 2272, 1176, 580, 262],
  [3840, 2272, 1176, 580, 22],
  [3840, 2272, 1176, 580, 515],
  [3840, 2272, 1176, 580, 259],
  [3840, 2272, 1176, 580, 19],
  [3840, 2272, 1176, 2068, 2051],
  [3840, 2272, 1176, 2068, 1027],
  [3840, 2272, 1176, 2068, 515],
  [3840, 2272, 1176, 2068, 19],
  [3840, 2272, 1176, 2068, 11],
  [3840, 2272, 1176, 2068, 7],
  [3840, 2272, 1176, 2054, 592],
  [3840, 2272, 1176, 2054, 580],
  [3840, 2272, 1176, 2054, 532],
  [3840, 2272, 1176, 2054, 577],
  [3840, 2272, 2076, 1155, 1104],
  [3840, 2272, 2076, 1155, 592],
  [3840, 2272, 2076, 1155, 578],
  [3840, 2272, 2076, 1155, 530],
  [3840, 2272, 1052, 2066, 2057],
  [3840, 2272, 1052, 2066, 521],
  [3840, 2272, 1052, 2066, 137],
  [3840, 2272, 1052, 2066, 1027],
  [3840, 2272, 1052, 2066, 515],
  [3840, 2272, 1052, 2066, 131],
  [3840, 2272, 1052, 2066, 11],
  [3840, 2272, 1052, 146, 74],
  [3840, 2272, 1052, 146, 137],
  [3840, 2272, 1052, 146, 67],
  [3840, 2272, 30, 1168, 1033],
  [3840, 2272, 30, 1168, 521],
  [3840, 2272, 30, 1153, 577],
  [3840, 2272, 30, 1153, 529],
  [3840, 2272, 30, 2065, 1168],
  [3840, 2272, 30, 2065, 1160],
  [3840, 2272, 30, 2065, 1153],
  [3840, 2272, 30, 2065, 1033],
  [3840, 2272, 30, 1041, 521],
  [3840, 2272, 30, 1041, 137],
  [3840, 2272, 1168, 1096, 648],
  [3840, 2272, 1168, 1096, 536],
  [3840, 2272, 1168, 1096, 56],
  [3840, 2272, 1168, 1096, 644],
  [3840, 2272, 1168, 1096, 1060],
  [3840, 2272, 1168, 1096, 548],
  [3840, 2272, 1168, 1096, 532],
  [3840, 2272, 1168, 1096, 52],
  [3840, 2272, 1168, 1096, 140],
  [3840, 2272, 1168, 1096, 28],
  [3840, 2272, 1168, 584, 262],
  [3840, 2272, 1168, 584, 22],
  [3840, 2272, 1168, 584, 7],
  [3840, 2272, 1168, 536, 276],
  [3840, 2272, 1168, 536, 84],
  [3840, 2272, 1168, 536, 268],
  [3840, 2272, 1168, 536, 76],
  [3840, 2272, 1168, 536, 518],
  [3840, 2272, 1168, 536, 262],
  [3840, 2272, 1168, 536, 70],
  [3840, 2272, 2072, 1168, 1096],
  [3840, 2272, 2072, 1168, 584],
  [3840, 2272, 2072, 1168, 1092],
  [3840, 2272, 2072, 1168, 580],
  [3840, 2272, 2072, 1168, 532],
  [3840, 2272, 2072, 1168, 1036],
  [3840, 2272, 2072, 1168, 524],
  [3840, 2272, 2072, 1168, 1030],
  [3840, 2272, 2072, 1168, 518],
  [3840, 2272, 2072, 1168, 22],
  [3840, 2272, 2072, 1156, 1027],
  [3840, 2272, 2072, 1156, 515],
  [3840, 2272, 2072, 1156, 19],
  [3840, 2272, 2072, 1156, 7],
  [3840, 2272, 2072, 1044, 524],
  [3840, 2272, 2072, 1044, 140],
  [3840, 2272, 2072, 1044, 530],
  [3840, 2272, 2072, 1044, 146],
  [3840, 2272, 2072, 1044, 1034],
  [3840, 2272, 2072, 1044, 522],
  [3840, 2272, 1048, 532, 140],
  [3840, 2272, 1048, 532, 274],
  [3840, 2272, 1048, 532, 146],
  [3840, 2272, 1048, 532, 266],
  [3840, 2272, 1048, 532, 138],
  [3840, 2272, 1048, 532, 14],
  [3840, 2272, 1048, 532, 259],
  [3840, 2272, 1048, 532, 131],
  [3840, 2272, 1048, 532, 19],
  [3840, 2272, 1048, 532, 11],
  [3840, 240, 2060, 1034, 517],
  [3840, 240, 2060, 1034, 133],
  [3840, 240, 2060, 1034, 7],
  [3840, 240, 2060, 138, 7],
  [3840, 240, 2060, 2051, 1034],
  [3840, 240, 2060, 2051, 138],
  [3840, 2240, 1184, 608, 280],
  [3840, 2240, 1184, 608, 152],
  [3840, 2240, 1184, 608, 28],
  [3840, 2240, 1184, 656, 352],
  [3840, 2240, 1184, 592, 152],
  [3840, 2240, 1184, 592, 56],
  [3840, 2240, 1184, 592, 268],
  [3840, 2240, 1184, 592, 140],
  [3840, 2240, 1184, 592, 44],
  [3840, 2240, 1184, 592, 14],
  [3840, 2240, 1184, 112, 76],
  [3840, 2240, 1184, 112, 28],
  [3840, 2240, 1184, 112, 14],
  [3840, 2240, 1184, 536, 112],
  [3840, 2240, 2096, 1184, 1036],
  [3840, 2240, 2096, 1184, 524],
  [3840, 2240, 2096, 1184, 140],
  [3840, 2240, 2096, 1184, 76],
  [3840, 2240, 2096, 1184, 14],
  [3840, 2240, 2096, 1160, 584],
  [3840, 2240, 2096, 1160, 552],
  [3840, 2240, 2096, 1160, 104],
  [3840, 2240, 2096, 1160, 644],
  [3840, 2240, 2096, 1160, 580]
]

private def allRoots : List (List Nat) :=
  roots1 ++ roots2 ++ roots3 ++ roots4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem coversCases : checkRoots allRoots 5 [] = true := by
  decide +kernel

theorem checked_completion_of
    (h1 : ∀ r ∈ roots1, ∃ tab, scan tab (8 - r.length) r = true)
    (h2 : ∀ r ∈ roots2, ∃ tab, scan tab (8 - r.length) r = true)
    (h3 : ∀ r ∈ roots3, ∃ tab, scan tab (8 - r.length) r = true)
    (h4 : ∀ r ∈ roots4, ∃ tab, scan tab (8 - r.length) r = true)
    (cs : List Nat) (h : Shape cs) (hm : Maximal cs) :
    Colored (cs ++ pairs cs) := by
  have ht : 5 ≤ cs.length := by have := h.2.2.2.2.2.2; omega
  have hc : ∀ r ∈ allRoots, ∃ tab, scan tab (8 - r.length) r = true := by
    intro r hr
    simp only [allRoots, List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact h1 r hr
    · exact h2 r hr
    · exact h3 r hr
    · exact h4 r hr
  exact scan_from_roots (p := []) ht h hm coversCases hc

end E19EightShortBlocks

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

open private Matrix column Valid complete Colorable from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private Valid.covered Valid.size Valid.linear Valid.hasLarge Valid.excess Valid.noFive
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

open Finset E19EightShortBlocks
open scoped Classical

private theorem col_linear {R : Matrix 8} (h : Valid R) {i j : Fin 8} (hne : i ≠ j) :
    (column R i ∩ column R j).card ≤ 1 := by
  by_contra! hbad
  obtain ⟨v, w, hv, hw, hvw⟩ := one_lt_card_iff.mp hbad
  have hv' := mem_inter.mp hv
  have hw' := mem_inter.mp hw
  have hsub : ({i, j} : Finset (Fin 8)) ⊆ R v ∩ R w := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_inter.mpr ⟨(mem_filter.mp hv'.1).2, (mem_filter.mp hw'.1).2⟩
    · exact mem_inter.mpr ⟨(mem_filter.mp hv'.2).2, (mem_filter.mp hw'.2).2⟩
  have hc := card_le_card hsub
  rw [card_pair hne] at hc
  exact (Nat.not_succ_le_self 1) (hc.trans ((Valid.linear h) v w hvw))

private theorem complete_eq_family (R : Matrix 8) :
    complete R = family (univ.image (column R)) := by
  ext a
  rw [mem_family]
  simp only [complete, mem_union, mem_filter, mem_powersetCard,
    subset_univ, true_and]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro hacard
  constructor
  · intro h b hb ha
    have htwo : 1 < a.card := by omega
    obtain ⟨v, w, hv, hw, hvw⟩ := one_lt_card_iff.mp htwo
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact Finset.disjoint_left.mp (h v hv w hw hvw) (mem_filter.mp (ha hv)).2 (mem_filter.mp (ha hw)).2
  · intro h v hv w hw hvw
    apply Finset.disjoint_left.mpr
    intro i hiv hiw
    have he : a = {v, w} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hv, singleton_subset_iff.mpr hw⟩)
      rw [card_pair hvw]
      omega
    apply h _ (mem_image_of_mem (column R) (mem_univ i))
    rw [he]
    exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hiv⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hiw⟩)⟩

private theorem from_scan
    (checked : ∀ cs : List Nat, Shape cs → Maximal cs → Colored (cs ++ pairs cs)) :
    H3 := by
  intro R hR h4
  let m (i : Fin 8) := encode12 (column R i)
  let raw := List.ofFn m
  have hb (a : Nat) (ha : a ∈ raw) : a < 4096 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact encode12_lt _
  obtain ⟨cs, ps, hp, e, rfl, hmax⟩ := exists_maximal_list raw hb
  have hmem (i : Fin 8) : move e (m i) ∈ ps.map (move e) :=
    List.mem_map.mpr ⟨_, hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩
  have hec (a : Nat) (ha : a ∈ ps.map (move e)) :
      ∃ i : Fin 8, a = move e (m i) := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp hz)
    exact ⟨i, rfl⟩
  have hcnt (i : Fin 8) : count12 (move e (m i)) = (column R i).card :=
    (move_size e (encode12_lt _)).trans (count12_encode12 _)
  have hshape (a : Nat) (ha : a ∈ ps.map (move e)) :
      a < 4096 ∧ (count12 a = 3 ∨ count12 a = 4) := by
    obtain ⟨i, rfl⟩ := hec a ha
    have hlo := ((Valid.size hR) i).1
    have hhi := h4 i
    exact ⟨move_bound _ _, by rw [hcnt]; omega⟩
  have hlinear : (ps.map (move e)).Pairwise (fun a b => count12 (a &&& b) ≤ 1) := by
    apply List.Perm.pairwise (hp.map _).symm
    · rw [show raw.map (move e) = List.ofFn (move e ∘ m) from List.map_ofFn]
      apply List.pairwise_ofFn.mpr
      intro i j hij
      simpa only [Function.comp_apply, intersection_move, m, decode12_encode12] using
        col_linear hR (ne_of_lt hij)
    · intro a b h
      rwa [Nat.and_comm]
  have hlen : (ps.map (move e)).length = 8 := by simp [hp.length_eq, raw]
  have hbudget : prefixBudget (ps.map (move e)) ≤ 4 := by
    have hsum := budget_eq (ps.map (move e)) (fun a ha => (hshape a ha).2)
    have hsum' := sum_perm (hp.map (move e)) (fun c => (count12 c).choose 2 - 1)
    have heq : ((raw.map (move e)).map (fun c => (count12 c).choose 2 - 1)).sum =
        ∑ i : Fin 8, ((column R i).card.choose 2 - 1) := by
      change ((List.ofFn m).map _ |>.map _).sum = _
      rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl (fun i _ => by simp [Function.comp_def, hcnt])
    rw [heq] at hsum'
    have h30 := (Valid.excess hR)
    omega
  have hcover : masksUnion (ps.map (move e)) = 4095 := by
    apply masksUnion_full (fun a ha => (hshape a ha).1)
    intro v
    obtain ⟨i, hi⟩ := (Valid.covered hR) (e.symm v)
    refine ⟨_, hmem i, ?_⟩
    rw [decode_move]
    dsimp only [m]
    rw [decode12_encode12, Finset.mem_map_equiv]
    exact mem_filter.mpr ⟨mem_univ _, hi⟩
  have hnot : ¬ Packing (ps.map (move e)) 5 := by
    intro hpk
    obtain ⟨g, hg⟩ := packing_exists_function hpk (by decide)
    apply (Valid.noFive hR)
    refine ⟨fun i => g (move e (m i)), ?_⟩
    intro i j hij hm
    apply hg _ (hmem i) _ (hmem j)
    · intro he
      have he' := congrArg decode12 he
      simp only [decode_move, m, decode12_encode12] at he'
      have heq := Finset.map_injective _ he'
      have hh := col_linear hR hij
      rw [← heq, inter_self] at hh
      have hlo := ((Valid.size hR) i).1
      omega
    · intro he
      have hh := intersection_move e (m i) (m j)
      rw [he, (count12_zero_iff 0).mpr rfl] at hh
      simp only [m, decode12_encode12] at hh
      exact (ne_of_gt (card_pos.mpr hm)) hh.symm
  have hbig : ∃ c ∈ ps.map (move e), count12 c = 4 := by
    obtain ⟨i, hi⟩ := (Valid.hasLarge hR)
    exact ⟨_, hmem i, by rw [hcnt]; have := h4 i; omega⟩
  have hcol := colorFamily (fun a ha => (hshape a ha).1)
    (checked _ ⟨hshape, hlinear, hbig, hbudget, hcover, hnot, hlen⟩ hmax)
  have hstate : stateOf12 raw = univ.image (column R) := by
    ext a
    simp only [mem_state, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact ⟨i, (decode12_encode12 _).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨m i, List.mem_ofFn.mpr ⟨i, rfl⟩, decode12_encode12 _⟩
  rw [state_move_perm e hp, hstate, ← map_family] at hcol
  rw [complete_eq_family R]
  exact pullback_good hcol

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1



namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1

/-- First balanced quarter of depth-5 roots pass the eight-block scan. -/
def H1 : Prop := ∀ r ∈ E19EightShortBlocks.roots1, ∃ tab, E19EightShortBlocks.scan tab (8 - r.length) r = true

/-- Second balanced quarter of depth-5 roots pass the eight-block scan. -/
def H2 : Prop := ∀ r ∈ E19EightShortBlocks.roots2, ∃ tab, E19EightShortBlocks.scan tab (8 - r.length) r = true

/-- Third balanced quarter of depth-5 roots pass the eight-block scan. -/
def H3 : Prop := ∀ r ∈ E19EightShortBlocks.roots3, ∃ tab, E19EightShortBlocks.scan tab (8 - r.length) r = true

/-- Fourth balanced quarter of depth-5 roots pass the eight-block scan. -/
def H4 : Prop := ∀ r ∈ E19EightShortBlocks.roots4, ∃ tab, E19EightShortBlocks.scan tab (8 - r.length) r = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 :=
  fun h1 h2 h3 h4 =>
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.from_scan (E19EightShortBlocks.checked_completion_of h1 h2 h3 h4)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
