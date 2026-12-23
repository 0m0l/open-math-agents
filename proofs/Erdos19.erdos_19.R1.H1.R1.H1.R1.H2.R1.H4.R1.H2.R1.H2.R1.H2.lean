import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1


/-!
Classify the projected lines on six points up to relabeling. For each profile,
normalize the occupied lines under its symmetries and order the frame labels
by first use. Each verified certificate gives seven disjoint classes and a
matching covering the vertices which could have six residual cross pairs.
-/

namespace E19SixOuter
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

/-- Lines entirely on the five-point side and the cone point. -/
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

private theorem frame_mask : encode12 frame = 31 := by decide +kernel
private theorem outer_mask : encode12 outer = 4032 := by decide +kernel

private def pairMasks (is js : List Nat) : List Nat :=
  is.flatMap fun i => (js.filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def outerPairs : List Nat := pairMasks (List.range' 6 6) (List.range' 6 6)
private def crossMasks : List Nat := pairMasks (List.range 6) (List.range' 6 6)

private def freePair (blocks : List Nat) (p : Nat) : Bool :=
  blocks.all (fun b => (b &&& p) != p)

private theorem state_cons (m : Nat) (ms : List Nat) :
    stateOf12 (m :: ms) = insert (decode12 m) (stateOf12 ms) := by
  simp [stateOf12, List.toFinset_cons, image_insert]

private theorem state_map (w : Nat) (e : Fin 12 ≃ Fin 12)
    (he : ∀ x, (e x).val = pos w x.val) (ms : List Nat) :
    stateOf12 (ms.map (moveMask w)) = (stateOf12 ms).image (Finset.map e.toEmbedding) := by
  induction ms with
  | nil => simp [stateOf12]
  | cons m ms ih => simp only [List.map_cons, state_cons, moveMask_decode he, image_insert, ih]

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


private structure Row where
  blocks : List Nat
  colors : List (List Nat)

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
  letI : Std.Symm (fun a b : Nat => a &&& b = 0) := ⟨fun a b h => by rwa [Nat.and_comm]⟩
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

private theorem base_covered (A : Finset (Fin 12)) (hA : A ∈ base) :
    encode12 A ∈ ([31,33,34,36,40,48] : List Nat) := by
  rcases mem_insert.mp hA with rfl | hA
  · simp [frame_mask]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    fin_cases x <;> simp [frame] at hx
    all_goals decide +kernel



private def Result (S : Blocks) : Prop :=
  ∃ R, R ⊆ cross S ∧ Fits R 1 ∧ Fits (cross S \ R) 5 ∧
    ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 7, Proper c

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

private theorem pullback {e : Point ≃ Point} (he : respects e)
    (S : Blocks) (h : Result (S.image (map e.toEmbedding))) : Result S := by
  let S' := S.image (map e.toEmbedding)
  obtain ⟨R',hsub,hm,hfit,c,hc⟩ := h
  let F := Equiv.prodCongr e e
  let R := (cross S).filter fun p => F p ∈ R'
  have hmoveR (p : Point × Point) (hp : p ∈ R) : F p ∈ R' := (mem_filter.mp hp).2
  have hmove (p : Fin 12 × Fin 12) (hp : p ∈ cross S \ R) : F p ∈ cross S' \ R' := by
    obtain ⟨hpc,hpr⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(cross_transport he S p).mpr hpc,
      fun hh => hpr (mem_filter.mpr ⟨hpc,hh⟩)⟩
  have hbound {G G' : Finset (Point × Point)} {k : ℕ}
      (htransport : ∀ p ∈ G, F p ∈ G')
      (f : Point × Point → Point) (hf : ∀ p, f (F p) = e (f p))
      (h : ∀ x, (G'.filter (fun p => f p = x)).card ≤ k) (x : Point) :
      (G.filter (fun p => f p = x)).card ≤ k := by
    let K := G.filter (fun p => f p = x)
    have hsub' : K.image F ⊆ G'.filter (fun p => f p = e x) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨htransport p hp', (hf p).trans (congrArg e heq)⟩
    change K.card ≤ k
    rw [← card_image_of_injective _ F.injective]
    exact (card_le_card hsub').trans (h _)
  refine ⟨R, filter_subset _ _,
    ⟨hbound hmoveR Prod.fst (fun _ => rfl) hm.1, hbound hmoveR Prod.snd (fun _ => rfl) hm.2⟩,
    ⟨hbound hmove Prod.fst (fun _ => rfl) hfit.1, hbound hmove Prod.snd (fun _ => rfl) hfit.2⟩, ?_⟩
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


/-- The empty profile followed by the nineteen nonempty outer profiles. -/
private def profiles : List (List Nat) :=
  [[], [448], [960], [1984], [448, 1600], [448, 3584], [448, 3648], [448, 1600, 2688], [448, 1600, 2688, 3328]]

private def largeCandidates : List Nat :=
  [448, 704, 1216, 2240, 832, 1344, 2368, 1600, 2624, 3136, 896, 1408, 2432, 1664, 2688, 3200, 1792, 2816, 3328, 3584, 960, 1472, 2496, 1728, 2752, 3264, 1856, 2880, 3392, 3648, 1920, 2944, 3456, 3712, 3840, 1984, 3008, 3520, 3776, 3904, 3968]

private def transitions : List (List (Nat × Nat × Nat)) :=
  [[(448, 1, 205163983024656), (704, 1, 205099558515216), (1216, 1, 203037974213136), (2240, 1, 153559950963216), (832, 1, 205091505451536), (1344, 1, 203029921149456), (2368, 1, 153551897899536), (1600, 1, 202836647621136), (2624, 1, 153358624371216), (3136, 1, 149235455767056), (896, 1, 205090750476816), (1408, 1, 203029166174736), (2432, 1, 153551142924816), (1664, 1, 202835892646416), (2688, 1, 153357869396496), (3200, 1, 149234700792336), (1792, 1, 202819786519056), (2816, 1, 153341763269136), (3328, 1, 149218594664976), (3584, 1, 148896472117776), (960, 2, 205163983024656), (1472, 2, 204133190873616), (2496, 2, 171147842040336), (1728, 2, 204004341854736), (2752, 2, 171018993021456), (3264, 2, 167926616568336), (1856, 2, 203992262259216), (2880, 2, 171006913425936), (3392, 2, 167914536972816), (3648, 2, 167656838935056), (1920, 2, 203991255626256), (2944, 2, 171005906792976), (3456, 2, 167913530339856), (3712, 2, 167655832302096), (3840, 2, 167635699642896), (1984, 3, 205163983024656), (3008, 3, 188671308608016), (3520, 3, 186609724305936), (3776, 3, 186416450777616), (3904, 3, 186400344650256), (3968, 3, 186399086359056)],
   [(1600, 4, 205163983024656), (2624, 4, 188671308608016), (3136, 4, 186609724305936), (1664, 4, 205163731366416), (2688, 4, 188671056949776), (3200, 4, 186609472647696), (1792, 4, 205155678302736), (2816, 4, 188663003886096), (3328, 4, 186601419584016), (3584, 5, 205163983024656), (3648, 6, 205163983024656), (3712, 6, 205163731366416), (3840, 6, 205155678302736)],
   [(3136, 6, 149235455767056), (3200, 6, 149234700792336), (3328, 6, 149218594664976), (3584, 6, 148896472117776)],
   [],
   [(2688, 7, 205163983024656), (3200, 7, 204133190873616), (2816, 7, 205159956492816), (3328, 7, 204129164341776)],
   [],
   [],
   [(3328, 8, 205163983024656)],
   []]

private def checkTransition (src : List Nat) (edge : Nat × Nat × Nat) : Bool :=
  let (b, j, w) := edge
  let img := (b :: src).map (moveMask w)
  let dst := profiles[j]?.getD []
  j < profiles.length && checkPerm w && img.all dst.contains && dst.all img.contains

private def checkProfile (i : Nat) : Bool :=
  let src := profiles[i]?.getD []
  let es := transitions[i]?.getD []
  src.all (· < 4096) && es.all (checkTransition src) &&
  (largeCandidates.filter (quickFits src)).all (fun b => (es.map Prod.fst).contains b)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem verifiedProfiles : (List.range profiles.length).all checkProfile = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem largeCandidate {A : Block} (hsub : A ⊆ outer)
    (h3 : 3 ≤ A.card) (h5 : A.card ≤ 5) : encode12 A ∈ largeCandidates := by
  have c : (List.range 4096).all (fun m =>
      !(m &&& 4032 == m && 3 ≤ count12 m && count12 m ≤ 5) ||
        largeCandidates.contains m) = true := by decide +kernel
  have hmask : encode12 A &&& 4032 = encode12 A := by
    rw [← outer_mask, ← encode12_inter, inter_eq_left.mpr hsub]
  have h := List.all_eq_true.mp c (encode12 A) (List.mem_range.mpr (encode12_lt A))
  simpa [hmask, count12_encode12, h3, h5, List.contains_iff_mem] using h

private theorem checked_step {i : Nat} (hi : i < profiles.length) (A : Block)
    (hA : A ⊆ outer) (h3 : 3 ≤ A.card) (h5 : A.card ≤ 5)
    (hfit : ∀ B ∈ stateOf12 (profiles[i]?.getD []), (A ∩ B).card ≤ 1) :
    ∃ j < profiles.length, ∃ e : Point ≃ Point, respects e ∧
      stateOf12 (profiles[j]?.getD []) =
        (insert A (stateOf12 (profiles[i]?.getD []))).image (Finset.map e.toEmbedding) := by
  let src := profiles[i]?.getD []
  let es := transitions[i]?.getD []
  have hc := List.all_eq_true.mp verifiedProfiles i (List.mem_range.mpr hi)
  change (src.all (· < 4096) && es.all (checkTransition src) &&
    (largeCandidates.filter (quickFits src)).all (fun b => (es.map Prod.fst).contains b)) = true at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
  have hmem : encode12 A ∈ largeCandidates.filter (quickFits src) := by
    refine List.mem_filter.mpr ⟨largeCandidate hA h3 h5, List.all_eq_true.mpr ?_⟩
    intro m hm
    rw [clearBit_zero_iff, ← encode12_decode12 (hc.1.1 m hm), ← encode12_inter,
      count12_encode12, inter_comm]
    exact hfit _ (mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩)
  obtain ⟨⟨b,j,w⟩, hb, hAb⟩ := List.mem_map.mp (hc.2 _ hmem)
  have ht := hc.1.2 _ hb
  simp only [checkTransition, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq] at ht
  obtain ⟨e, he, hepos⟩ := perm_of_check ht.1.1.2
  refine ⟨j, ht.1.1.1, e, he, ?_⟩
  have eq : (profiles[j]?.getD []).toFinset = ((b :: src).map (moveMask w)).toFinset := by
    ext m
    simp only [List.mem_toFinset]
    exact ⟨ht.2 m, ht.1.2 m⟩
  change stateOf12 (profiles[j]?.getD []) =
      (insert A (stateOf12 src)).image (map e.toEmbedding)
  rw [stateOf12, eq]
  change stateOf12 ((b :: src).map (moveMask w)) = _
  rw [state_map w e hepos, state_cons]
  simp only [show b = encode12 A from hAb, decode12_encode12]

private theorem normalize (J : Blocks)
    (hshape : ∀ A ∈ J, A ⊆ outer ∧ 3 ≤ A.card ∧ A.card ≤ 5)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ i < profiles.length, ∃ e : Point ≃ Point, respects e ∧
      stateOf12 (profiles[i]?.getD []) = J.image (Finset.map e.toEmbedding) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, by decide, Equiv.refl _, fun _ => rfl, by simp [profiles, stateOf12]⟩
  | @insert A J ha ih =>
    obtain ⟨i, hi, e, he, hj⟩ :=
      ih (fun B hB => hshape B (mem_insert_of_mem hB))
        (fun B hB C hC => hlin B (mem_insert_of_mem hB) C (mem_insert_of_mem hC))
    obtain ⟨hAo, h3, h5⟩ := hshape A (mem_insert_self _ _)
    let B := A.map e.toEmbedding
    have hBo : B ⊆ outer := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (respects_outer he y).mpr (hAo hy)
    have hfit : ∀ C ∈ stateOf12 (profiles[i]?.getD []), (B ∩ C).card ≤ 1 := by
      intro C hC
      rw [hj] at hC
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
      change (A.map e.toEmbedding ∩ D.map e.toEmbedding).card ≤ 1
      rw [← map_inter, card_map]
      exact hlin A (mem_insert_self _ _) D (mem_insert_of_mem hD)
        (fun eq => ha (eq.symm ▸ hD))
    obtain ⟨j, hj', f, hf, hd⟩ := checked_step hi B hBo
      (by simpa [B] using h3) (by simpa [B] using h5) hfit
    refine ⟨j, hj', e.trans f, fun x => (hf (e x)).trans (he x), ?_⟩
    rw [hd, hj, image_insert, image_image, image_insert]
    simp only [B, map_twice]
    congr 1
    congr 1
    funext X
    exact map_twice e f X

/-- Supply the two-point lines left over after the large lines cover their pairs. -/
private def outerLines (i : Nat) : List Nat :=
  let large := profiles[i]?.getD []
  large ++ outerPairs.filter (freePair large)

/-- Labels zero through four attach that frame point. Label five leaves
the outer line unchanged. -/
private def attachFrame (m : Nat) (label : Fin 6) : Nat :=
  if label.val < 5 then m ||| (2 ^ label.val) else m

private def innerLines (i : Nat) (label : Nat → Fin 6) : List Nat :=
  (outerLines i).map (fun m => attachFrame m (label m))

private def SpaceValid (blocks : List Nat) : Prop :=
  let S := stateOf12 blocks
  (∀ A ∈ S, A.card ≤ 5) ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) ∧
  (4 ≤ (S.filter fun A => 3 ≤ A.card).card) ∧
  (∀ x ∈ outer, ∃ A ∈ S, 3 ≤ A.card ∧ x ∈ A) ∧
  (∑ A ∈ S, (A.card.choose 2 - 1)) ≤ 21

/-- Check the line size, linearity, support, and cost on the finite mask set. -/
private def Valid (blocks : List Nat) : Prop :=
  let M := blocks.toFinset
  let big := M.filter (fun m => 3 ≤ count12 m)
  (∀ a ∈ M, count12 a ≤ 5) ∧
  (∀ a ∈ M, ∀ b ∈ M, a ≠ b → count12 (a &&& b) ≤ 1) ∧
  (4 ≤ big.card) ∧
  (∀ j ∈ (List.range' 6 6).toFinset, ∃ m ∈ big, m.testBit j = true) ∧
  (∑ m ∈ M, ((count12 m).choose 2 - 1)) ≤ 21

private theorem valid_masks {blocks : List Nat} (hb : ∀ m ∈ blocks, m < 4096)
    (h : SpaceValid blocks) : Valid blocks := by
  let M := blocks.toFinset
  let big := M.filter (fun m => 3 ≤ count12 m)
  have hLt (m : Nat) (hm : m ∈ M) : m < 4096 := hb m (List.mem_toFinset.mp hm)
  have henc (m : Nat) (hm : m ∈ M) : encode12 (decode12 m) = m :=
    encode12_decode12 (hLt m hm)
  have hcard (m : Nat) (hm : m ∈ M) : (decode12 m).card = count12 m := by
    rw [← count12_encode12, henc m hm]
  have hinj : Set.InjOn decode12 (↑M : Set Nat) := by
    intro a ha b hb eq
    exact (henc a ha).symm.trans ((congrArg encode12 eq).trans (henc b hb))
  have hmem (m : Nat) (hm : m ∈ M) : decode12 m ∈ stateOf12 blocks := mem_image_of_mem _ hm
  have hbig : big.image decode12 = (stateOf12 blocks).filter (fun a => 3 ≤ a.card) := by
    ext A
    constructor
    · intro ha
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
      obtain ⟨hm',h3⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hmem m hm', (hcard m hm').symm ▸ h3⟩
    · intro ha
      obtain ⟨hA,h3⟩ := mem_filter.mp ha
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,hcard m hm ▸ h3⟩,rfl⟩
  have hbigcard : big.card = ((stateOf12 blocks).filter (fun a => 3 ≤ a.card)).card := by
    rw [← hbig, card_image_of_injOn (hinj.mono fun _ hm => (mem_filter.mp hm).1)]
  obtain ⟨hs,hl,hn,hcov,hcost⟩ := h
  refine ⟨?_,?_,by rwa [hbigcard],?_,?_⟩
  · intro a ha
    exact hcard a ha ▸ hs _ (hmem a ha)
  · intro a ha b hb hab
    rw [← henc a ha, ← henc b hb, ← encode12_inter, count12_encode12]
    exact hl _ (hmem a ha) _ (hmem b hb) (fun eq => hab (hinj ha hb eq))
  · intro j hj
    obtain ⟨hj5,hj12⟩ := List.mem_range'_1.mp (List.mem_toFinset.mp hj)
    let x : Point := ⟨j, by omega⟩
    have hxO : x ∈ outer := mem_filter.mpr ⟨mem_univ _, hj5⟩
    obtain ⟨A,ha,h3,hxa⟩ := hcov x hxO
    have ha' : A ∈ big.image decode12 := hbig.symm ▸ mem_filter.mpr ⟨ha,h3⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha'
    exact ⟨m,hm,(mem_filter.mp hxa).2⟩
  · change (∑ m ∈ M, ((count12 m).choose 2 - 1)) ≤ 21
    change (∑ a ∈ M.image decode12, (a.card.choose 2 - 1)) ≤ 21 at hcost
    rw [sum_image (fun _ ha _ hb => hinj ha hb)] at hcost
    calc
      (∑ m ∈ M, ((count12 m).choose 2 - 1)) =
          (∑ m ∈ M, ((decode12 m).card.choose 2 - 1)) :=
        sum_congr rfl (fun m hm => by rw [hcard m hm])
      _ ≤ 21 := hcost

private theorem largePart (S : Blocks)
    (e : Point ≃ Point) (he : respects e) :
    (((S.image (map e.toEmbedding)).image (fun A => A ∩ outer)).filter
      (fun A => 3 ≤ A.card)) =
    (((S.image (fun A => A ∩ outer)).filter (fun A => 3 ≤ A.card)).image
      (map e.toEmbedding)) := by
  rw [image_image]
  ext A
  simp only [mem_filter, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨⟨B,hB,rfl⟩,h3⟩
    rw [map_keep_inter (respects_outer he)] at h3 ⊢
    exact ⟨B ∩ outer, ⟨⟨B,hB,rfl⟩, by simpa using h3⟩, rfl⟩
  · rintro ⟨D,⟨⟨B,hB,rfl⟩,h3⟩,rfl⟩
    exact ⟨⟨B, hB, map_keep_inter (respects_outer he) B⟩, by simpa using h3⟩

private theorem projected_inj {S : Blocks}
    (hsize : ∀ A ∈ S, 2 ≤ (A ∩ outer).card)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Block} (ha : A ∈ S) (hb : B ∈ S)
    (eq : A ∩ outer = B ∩ outer) : A = B := by
  by_contra hne
  have hsub : A ∩ outer ⊆ A ∩ B :=
    subset_inter inter_subset_left (eq ▸ inter_subset_left)
  have := card_le_card hsub
  have := hsize A ha
  have := hlin A ha B hb hne
  omega

private theorem outer_mem_masks :
    outerPairs.all (fun m => decide ((decode12 m).card = 2 ∧ decode12 m ⊆ outer)) = true := by
  decide +kernel

private theorem outer_complete {S : Blocks} {i : Nat}
    (hi : i < profiles.length)
    (hp : stateOf12 (profiles[i]?.getD []) =
      (S.image (fun A => A ∩ outer)).filter (fun A => 3 ≤ A.card))
    (hsize : ∀ A ∈ S, 2 ≤ (A ∩ outer).card)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hcov : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∈ A) :
    ∀ m, m ∈ outerLines i ↔ ∃ A ∈ S, encode12 (A ∩ outer) = m := by
  let large := profiles[i]?.getD []
  have hb : ∀ m ∈ large, m < 4096 := by
    have hc := List.all_eq_true.mp verifiedProfiles i (List.mem_range.mpr hi)
    simp only [checkProfile, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  have hL (m : Nat) : m ∈ large ↔
      ∃ A ∈ S, 3 ≤ (A ∩ outer).card ∧ encode12 (A ∩ outer) = m := by
    constructor
    · intro hm
      have hd : decode12 m ∈ stateOf12 large :=
        mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩
      rw [hp] at hd
      obtain ⟨hmem,h3⟩ := mem_filter.mp hd
      obtain ⟨A,hA,heq⟩ := mem_image.mp hmem
      exact ⟨A,hA,heq ▸ h3, by rw [heq, encode12_decode12 (hb m hm)]⟩
    · rintro ⟨A,hA,h3,rfl⟩
      have hd : A ∩ outer ∈ stateOf12 large := hp.symm ▸
        mem_filter.mpr ⟨mem_image_of_mem _ hA,h3⟩
      obtain ⟨m,hm,eq⟩ := mem_image.mp hd
      have hm' := List.mem_toFinset.mp hm
      rw [← eq, encode12_decode12 (hb m hm')]
      exact hm'
  intro m
  change m ∈ large ++ outerPairs.filter (freePair large) ↔ _
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro (hm | ⟨hm,hf⟩)
    · obtain ⟨A,hA,_,eq⟩ := (hL m).mp hm
      exact ⟨A,hA,eq⟩
    · have hmB : m < 4096 := by
        have hbound : outerPairs.all (· < 4096) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hbound m hm)
      obtain ⟨hcard,hsub⟩ := of_decide_eq_true (List.all_eq_true.mp outer_mem_masks m hm)
      obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp hcard
      obtain ⟨A,hA,hx,hy⟩ := hcov x (hsub (heq ▸ mem_insert_self _ _))
        y (hsub (heq ▸ mem_insert_of_mem (mem_singleton_self _))) hxy
      have hs : decode12 m ⊆ A ∩ outer := by
        intro z hz
        refine mem_inter.mpr ⟨?_, hsub hz⟩
        rw [heq] at hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rwa [mem_singleton.mp hz]
      have hs3 : ¬ 3 ≤ (A ∩ outer).card := by
        intro hh
        have hd : A ∩ outer ∈ stateOf12 large := hp.symm ▸
          mem_filter.mpr ⟨mem_image_of_mem _ hA, hh⟩
        exact (mask_free (row := ⟨large, []⟩) hb (decode12 m)).mp
          (by rwa [encode12_decode12 hmB]) _ hd hs
      have he : decode12 m = A ∩ outer := eq_of_subset_of_card_le hs (by omega)
      exact ⟨A,hA,by rw [← he, encode12_decode12 hmB]⟩
  · rintro ⟨A,hA,rfl⟩
    by_cases h3 : 3 ≤ (A ∩ outer).card
    · exact Or.inl ((hL _).mpr ⟨A,hA,h3,rfl⟩)
    right
    have ha2 := hsize A hA
    obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp (show (A ∩ outer).card = 2 by omega)
    have hx := (mem_inter.mp (heq ▸ mem_insert_self x {y})).2
    have hy := (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self y))).2
    refine ⟨?_, (mask_free (row := ⟨large, []⟩) hb _).mpr ?_⟩
    · rw [heq]
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact outer_pair_mask hx hy hlt
      · rw [pair_comm]
        exact outer_pair_mask hy hx hlt
    · intro D hD hsub
      rw [hp] at hD
      obtain ⟨hmem,hB3⟩ := mem_filter.mp hD
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hmem
      have hne : A ≠ B := by intro eq; subst B; omega
      have hc := hlin A hA B hB hne
      have hc' : (A ∩ outer).card ≤ (A ∩ B).card :=
        card_le_card (subset_inter inter_subset_left (hsub.trans inter_subset_left))
      omega

private theorem encode_union (A B : Block) : encode12 (A ∪ B) = encode12 A ||| encode12 B := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_encode12_nat, mem_union]
  aesop

private theorem label_exists (A : Block) (hc : cone ∉ A) (hf : (A ∩ frame).card ≤ 1) :
    ∃ a : Fin 6, attachFrame (encode12 (A ∩ outer)) a = encode12 A := by
  rcases Nat.eq_zero_or_pos (A ∩ frame).card with h0 | h1
  · have he := inner_partition A hc
    rw [card_eq_zero.mp h0, empty_union] at he
    exact ⟨5, by rw [he]; rfl⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show (A ∩ frame).card = 1 by omega)
    have hxf := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hx4 : x.val < 5 := by simpa [frame] using hxf
    have he := inner_partition A hc
    have hxenc : encode12 {x} = 2 ^ x.val := by simp [encode12]
    rw [hx] at he
    have ha := congrArg encode12 he
    rw [encode_union, hxenc] at ha
    exact ⟨⟨x.val, by omega⟩, by simpa [attachFrame, hx4, Nat.or_comm] using ha⟩

private theorem reconstruct {S : Blocks} {i : Nat} (hi : i < profiles.length)
    (hp : stateOf12 (profiles[i]?.getD []) =
      (S.image (fun A => A ∩ outer)).filter (fun A => 3 ≤ A.card))
    (hsize : ∀ A ∈ S, cone ∉ A ∧ 2 ≤ (A ∩ outer).card ∧ (A ∩ frame).card ≤ 1)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hcov : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∈ A) :
    ∃ label : Nat → Fin 6, stateOf12 (innerLines i label) = S ∧
      ∀ m ∈ innerLines i label, m < 4096 := by
  classical
  have ho := outer_complete hi hp (fun A ha => (hsize A ha).2.1) hlin hcov
  have hex (m : Nat) (hm : m ∈ outerLines i) :
      ∃ l : Fin 6, ∃ A ∈ S, encode12 (A ∩ outer) = m ∧ attachFrame m l = encode12 A := by
    obtain ⟨A,ha,rfl⟩ := (ho m).mp hm
    obtain ⟨l,hl⟩ := label_exists A (hsize A ha).1 (hsize A ha).2.2
    exact ⟨l,A,ha,rfl,hl⟩
  let label (m : Nat) : Fin 6 := if hm : m ∈ outerLines i then (hex m hm).choose else 5
  have he (m : Nat) (hm : m ∈ outerLines i) :
      ∃ A ∈ S, encode12 (A ∩ outer) = m ∧ attachFrame m (label m) = encode12 A := by
    simpa only [label, dif_pos hm] using (hex m hm).choose_spec
  refine ⟨label, ?_, ?_⟩
  · ext A
    simp only [stateOf12, innerLines, mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
      obtain ⟨B,hB,_,eq⟩ := he m hm
      rwa [eq, decode12_encode12]
    · intro ha
      let m := encode12 (A ∩ outer)
      have hm := (ho m).mpr ⟨A,ha,rfl⟩
      obtain ⟨B,hB,hBeq,hcol⟩ := he m hm
      have eq := projected_inj (fun A ha => (hsize A ha).2.1) hlin hB ha
        (encode12_injective hBeq)
      exact ⟨attachFrame m (label m),⟨m,hm,rfl⟩,by rw [hcol,decode12_encode12,eq]⟩
  · intro m hm
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hm
    obtain ⟨A,_,_,eq⟩ := he p hp'
    rw [eq]
    exact encode12_lt A



private def baseMasks : List Nat := [31, 33, 34, 36, 40, 48]

private def crossHits (ms : List Nat) : List Nat :=
  ms.filter fun m => m &&& 63 != 0 && m &&& 4032 != 0

private def joined (ms : List Nat) : Nat := ms.foldr (· ||| ·) 0

private theorem bit_joined (ms : List Nat) (x : Nat) :
    (joined ms).testBit x = true ↔ ∃ m ∈ ms, m.testBit x = true := by
  induction ms with
  | nil => simp [joined]
  | cons m ms ih =>
    simp only [joined, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    change (m.testBit x = true ∨ (joined ms).testBit x = true) ↔ _
    rw [ih]
    simp

private def selectPairs (blocks : List Nat) : List Nat :=
  let hit := joined (crossHits blocks)
  let order (start : Nat) :=
    let side := List.range' start 6
    side.filter (fun i => !(hit.testBit i)) ++ side.filter hit.testBit
  ((order 0).zip (order 6)).filterMap fun (i, j) =>
    if hit.testBit i && hit.testBit j then none else some ((2 ^ i) ||| (2 ^ j))

private def checkWitness (blocks pairs : List Nat) (colors : List (List Nat)) : Bool :=
  (colors.length == 7) &&
  colors.all (fun ms => pairwiseDisjoint ms 0) &&
  (baseMasks ++ blocks ++ pairs).all colors.flatten.contains &&
  pairwiseDisjoint pairs 0 &&
  (joined (crossHits (pairs ++ blocks)) == 4095)

private lemma hit_point {m : Nat} (hm : m < 4096) (hs : m ∈ crossHits [m]) :
    (∃ x ∈ decode12 m, x ∉ outer) ∧ (∃ y ∈ decode12 m, y ∈ outer) := by
  have hi : m &&& 63 ≠ 0 ∧ m &&& 4032 ≠ 0 := by
    simpa [crossHits] using hs
  have hside : encode12 (univ \ outer) = 63 := by decide +kernel
  have hl := (inter12_nonzero_iff (decode12 m) (univ \ outer)).mp
    (by simpa only [encode12_decode12 hm, hside] using hi.1)
  have hr := (inter12_nonzero_iff (decode12 m) outer).mp
    (by simpa only [encode12_decode12 hm, outer_mask] using hi.2)
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  exact ⟨⟨x,(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩,y,mem_inter.mp hy⟩

private theorem color_result (blocks pairs : List Nat) (colors : List (List Nat))
    (hb : ∀ m ∈ blocks, m < 4096)
    (hp : ∀ p ∈ pairs, p ∈ crossMasks)
    (hw : checkWitness blocks pairs colors = true) : Result (stateOf12 blocks) := by
  classical
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hw
  obtain ⟨⟨⟨⟨hlen,hdisj⟩,hcover⟩,hmatching⟩,hhit⟩ := hw
  let S := stateOf12 blocks
  let mask (p : Point × Point) := encode12 {p.1,p.2}
  let R := (cross S).filter (fun p => pairs.contains (mask p))
  have hR : R ⊆ cross S := filter_subset _ _
  have hd : pairs.Pairwise (fun a b => a &&& b = 0) :=
    (disjoint_of_check _ 0 hmatching).2
  letI : Std.Symm (fun a b : Nat => a &&& b = 0) := ⟨fun a b h => by rwa [Nat.and_comm]⟩
  have hmatch (f : Point × Point → Point) (hf : ∀ p, f p ∈ ({p.1,p.2} : Block))
      (x : Point) : (R.filter fun p => f p = x).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp' q hq'
    obtain ⟨hpR, hpx⟩ := mem_filter.mp hp'
    obtain ⟨hqR, hqx⟩ := mem_filter.mp hq'
    by_contra hne
    have hm : mask p ≠ mask q := fun eq => hne (pair_encode_inj_on (hR hpR) (hR hqR) eq)
    have hz := hd.forall (List.contains_iff_mem.mp (mem_filter.mp hpR).2)
      (List.contains_iff_mem.mp (mem_filter.mp hqR).2) hm
    exact (inter12_nonzero_iff _ _).mpr
      ⟨x,mem_inter.mpr ⟨hpx ▸ hf p,hqx ▸ hf q⟩⟩ hz
  have hpairshape : crossMasks.all (fun m =>
      decide (m < 4096 ∧ ∃ x ∈ univ \ outer, ∃ y ∈ outer, decode12 m = {x,y})) = true := by
    decide +kernel
  have hmissing (v : Point) : ∃ x ∈ (univ \ outer : Block), ∃ y ∈ outer,
      (v = x ∨ v = y) ∧ (x,y) ∉ cross S \ R := by
    have hv : (joined (crossHits (pairs ++ blocks))).testBit v.val = true := by
      rw [hhit, show 4095 = encode12 (univ : Block) by decide +kernel, testBit_encode12]
      exact mem_univ _
    obtain ⟨m,hm,hvm⟩ := (bit_joined _ _).mp hv
    have hv' : v ∈ decode12 m := mem_filter.mpr ⟨mem_univ _,hvm⟩
    have hsrc := (List.mem_filter.mp hm).1
    rcases List.mem_append.mp hsrc with hp' | hb'
    · obtain ⟨hmB,x,hx,y,hy,hm⟩ := of_decide_eq_true
        (List.all_eq_true.mp hpairshape m (hp _ hp'))
      refine ⟨x,hx,y,hy,by simpa [hm] using hv',?_⟩
      intro h
      obtain ⟨hc,hr⟩ := mem_sdiff.mp h
      exact hr (mem_filter.mpr ⟨hc, List.contains_iff_mem.mpr
        (by change encode12 ({x,y} : Block) ∈ pairs; rwa [← hm, encode12_decode12 hmB])⟩)
    · have hs' : m ∈ crossHits [m] :=
        List.mem_filter.mpr ⟨by simp,(List.mem_filter.mp hm).2⟩
      obtain ⟨⟨x,hxm,hx⟩,y,hym,hy⟩ := hit_point (hb _ hb') hs'
      have hmS : decode12 m ∈ S := mem_image_of_mem _ (List.mem_toFinset.mpr hb')
      by_cases hvO : v ∈ outer
      · refine ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,v,hvO,Or.inr rfl,?_⟩
        intro h
        exact (cross_mem.mp (mem_sdiff.mp h).1).2.2 _ hmS
          (insert_subset_iff.mpr ⟨hxm,singleton_subset_iff.mpr hv'⟩)
      · refine ⟨v,mem_sdiff.mpr ⟨mem_univ _,hvO⟩,y,hy,Or.inl rfl,?_⟩
        intro h
        exact (cross_mem.mp (mem_sdiff.mp h).1).2.2 _ hmS
          (insert_subset_iff.mpr ⟨hv',singleton_subset_iff.mpr hym⟩)
  have hdeg (side opp : Block) (hopp : opp.card = 6)
      (f g : Point × Point → Point)
      (hinj : ∀ p q, f p = f q → g p = g q → p = q)
      (hf : ∀ p ∈ cross S, f p ∈ side)
      (hg : ∀ p ∈ cross S, g p ∈ opp)
      (hmiss : ∀ v ∈ side, ∃ p, f p = v ∧ g p ∈ opp ∧ p ∉ cross S \ R)
      (v : Point) : ((cross S \ R).filter fun p => f p = v).card ≤ 5 := by
    let G := (cross S \ R).filter fun p => f p = v
    by_cases hv : v ∈ side
    · obtain ⟨q,hq,hqo,hqm⟩ := hmiss v hv
      have hi : Set.InjOn g (↑G : Set (Point × Point)) := by
        intro p hp p' hp' e
        exact hinj _ _ ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) e
      have hs : G.image g ⊆ opp.erase (g q) := by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        obtain ⟨hg',hfp⟩ := mem_filter.mp hp
        exact mem_erase.mpr ⟨fun he => hqm (hinj _ _ (hfp.trans hq.symm) he ▸ hg'),
          hg _ (mem_sdiff.mp hg').1⟩
      have hle := card_le_card hs
      rw [card_image_of_injOn hi, card_erase_of_mem hqo, hopp] at hle
      exact hle
    · have hnil : G = ∅ := not_nonempty_iff_eq_empty.mp (by
        rintro ⟨p,hp⟩
        rw [← (mem_filter.mp hp).2] at hv
        exact hv (hf _ (mem_sdiff.mp (mem_filter.mp hp).1).1))
      change G.card ≤ 5
      simp [hnil]
  have hleft : (univ \ outer : Block).card = 6 := by decide
  have hright : outer.card = 6 := by decide
  have hf (p : Point × Point) (hp' : p ∈ cross S) : p.1 ∈ (univ \ outer : Block) :=
    mem_sdiff.mpr ⟨mem_univ _,(cross_mem.mp hp').1⟩
  have hg (p : Point × Point) (hp' : p ∈ cross S) : p.2 ∈ outer := (cross_mem.mp hp').2.1
  have hfit : Fits (cross S \ R) 5 := by
    constructor
    · apply hdeg _ _ hright Prod.fst Prod.snd (fun _ _ => Prod.ext) hf hg
      intro v hv
      obtain ⟨x,hx,y,hy,hv',hm⟩ := hmissing v
      exact ⟨(x,y), (hv'.resolve_right fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hy)).symm,hy,hm⟩
    · apply hdeg _ _ hleft Prod.snd Prod.fst (fun _ _ h e => Prod.ext e h) hg hf
      intro v hv
      obtain ⟨x,hx,y,hy,hv',hm⟩ := hmissing v
      exact ⟨(x,y), (hv'.resolve_left fun e => (mem_sdiff.mp hx).2 (e ▸ hv)).symm,hx,hm⟩
  refine ⟨R,hR,⟨hmatch Prod.fst (fun _ => mem_insert_self _ _),
    hmatch Prod.snd (fun _ => mem_insert_of_mem (mem_singleton_self _))⟩,hfit,?_⟩
  obtain ⟨c,hc⟩ := color_sound (row := ⟨blocks,colors⟩) hlen hdisj
  have hcases (A : Block) (hA : A ∈ base ∪ S ∪ crossPairs R) :
      encode12 A ∈ colors.flatten := by
    apply hcover
    rcases mem_union.mp hA with hA | hA
    · apply List.mem_append_left
      rcases mem_union.mp hA with hA | hA
      · exact List.mem_append_left _ (base_covered A hA)
      · obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
        have hm' := List.mem_toFinset.mp hm
        rw [encode12_decode12 (hb m hm')]
        exact List.mem_append_right _ hm'
    · obtain ⟨⟨x,y⟩,hr,rfl⟩ := mem_image.mp hA
      exact List.mem_append_right _ (List.contains_iff_mem.mp (mem_filter.mp hr).2)
  exact ⟨fun A => c A.val, fun A B hne hmeet =>
    hc _ _ (hcases _ A.property) (hcases _ B.property) (fun h => hne (Subtype.ext h)) hmeet⟩

private def automorphismData : Array (List (Nat × Nat × List Nat)) := #[
  [],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
   (0xab9876543210, 0xab9876543210, [0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 11, 10, 12]),
   (0xb9a876543210, 0xb9a876543210, [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11]),
   (0x9ba876543210, 0xa9b876543210, [0, 3, 1, 2, 6, 4, 5, 9, 7, 8, 11, 12, 10]),
   (0xa9b876543210, 0x9ba876543210, [0, 2, 3, 1, 5, 6, 4, 8, 9, 7, 12, 10, 11]),
   (0x9ab876543210, 0x9ab876543210, [0, 3, 2, 1, 6, 5, 4, 9, 8, 7, 12, 11, 10]),
   (0xba9786543210, 0xba9786543210, [0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12]),
   (0xab9786543210, 0xab9786543210, [0, 1, 3, 2, 7, 9, 8, 4, 6, 5, 11, 10, 12]),
   (0xb9a786543210, 0xb9a786543210, [0, 2, 1, 3, 8, 7, 9, 5, 4, 6, 10, 12, 11]),
   (0x9ba786543210, 0xa9b786543210, [0, 3, 1, 2, 9, 7, 8, 6, 4, 5, 11, 12, 10]),
   (0xa9b786543210, 0x9ba786543210, [0, 2, 3, 1, 8, 9, 7, 5, 6, 4, 12, 10, 11]),
   (0x9ab786543210, 0x9ab786543210, [0, 3, 2, 1, 9, 8, 7, 6, 5, 4, 12, 11, 10]),
   (0xba9867543210, 0xba9867543210, [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12]),
   (0xab9867543210, 0xab9867543210, [0, 4, 6, 5, 1, 3, 2, 7, 9, 8, 11, 10, 12]),
   (0xb9a867543210, 0xb9a867543210, [0, 5, 4, 6, 2, 1, 3, 8, 7, 9, 10, 12, 11]),
   (0x9ba867543210, 0xa9b867543210, [0, 6, 4, 5, 3, 1, 2, 9, 7, 8, 11, 12, 10]),
   (0xa9b867543210, 0x9ba867543210, [0, 5, 6, 4, 2, 3, 1, 8, 9, 7, 12, 10, 11]),
   (0x9ab867543210, 0x9ab867543210, [0, 6, 5, 4, 3, 2, 1, 9, 8, 7, 12, 11, 10]),
   (0xba9687543210, 0xba9768543210, [0, 7, 8, 9, 1, 2, 3, 4, 5, 6, 10, 11, 12]),
   (0xab9687543210, 0xab9768543210, [0, 7, 9, 8, 1, 3, 2, 4, 6, 5, 11, 10, 12]),
   (0xb9a687543210, 0xb9a768543210, [0, 8, 7, 9, 2, 1, 3, 5, 4, 6, 10, 12, 11]),
   (0x9ba687543210, 0xa9b768543210, [0, 9, 7, 8, 3, 1, 2, 6, 4, 5, 11, 12, 10]),
   (0xa9b687543210, 0x9ba768543210, [0, 8, 9, 7, 2, 3, 1, 5, 6, 4, 12, 10, 11]),
   (0x9ab687543210, 0x9ab768543210, [0, 9, 8, 7, 3, 2, 1, 6, 5, 4, 12, 11, 10]),
   (0xba9768543210, 0xba9687543210, [0, 4, 5, 6, 7, 8, 9, 1, 2, 3, 10, 11, 12]),
   (0xab9768543210, 0xab9687543210, [0, 4, 6, 5, 7, 9, 8, 1, 3, 2, 11, 10, 12]),
   (0xb9a768543210, 0xb9a687543210, [0, 5, 4, 6, 8, 7, 9, 2, 1, 3, 10, 12, 11]),
   (0x9ba768543210, 0xa9b687543210, [0, 6, 4, 5, 9, 7, 8, 3, 1, 2, 11, 12, 10]),
   (0xa9b768543210, 0x9ba687543210, [0, 5, 6, 4, 8, 9, 7, 2, 3, 1, 12, 10, 11]),
   (0x9ab768543210, 0x9ab687543210, [0, 6, 5, 4, 9, 8, 7, 3, 2, 1, 12, 11, 10]),
   (0xba9678543210, 0xba9678543210, [0, 7, 8, 9, 4, 5, 6, 1, 2, 3, 10, 11, 12]),
   (0xab9678543210, 0xab9678543210, [0, 7, 9, 8, 4, 6, 5, 1, 3, 2, 11, 10, 12]),
   (0xb9a678543210, 0xb9a678543210, [0, 8, 7, 9, 5, 4, 6, 2, 1, 3, 10, 12, 11]),
   (0x9ba678543210, 0xa9b678543210, [0, 9, 7, 8, 6, 4, 5, 3, 1, 2, 11, 12, 10]),
   (0xa9b678543210, 0x9ba678543210, [0, 8, 9, 7, 5, 6, 4, 2, 3, 1, 12, 10, 11]),
   (0x9ab678543210, 0x9ab678543210, [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 11, 10])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
   (0xab9876543210, 0xab9876543210, [0, 2, 1, 4, 3, 6, 5, 8, 7, 9]),
   (0xba8976543210, 0xba8976543210, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9]),
   (0xab8976543210, 0xab8976543210, [0, 2, 1, 4, 3, 8, 7, 6, 5, 9]),
   (0xba9786543210, 0xba9786543210, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9]),
   (0xab9786543210, 0xab9786543210, [0, 2, 1, 6, 5, 4, 3, 8, 7, 9]),
   (0xba7986543210, 0xba8796543210, [0, 1, 2, 7, 8, 3, 4, 5, 6, 9]),
   (0xab7986543210, 0xab8796543210, [0, 2, 1, 8, 7, 4, 3, 6, 5, 9]),
   (0xba8796543210, 0xba7986543210, [0, 1, 2, 5, 6, 7, 8, 3, 4, 9]),
   (0xab8796543210, 0xab7986543210, [0, 2, 1, 6, 5, 8, 7, 4, 3, 9]),
   (0xba7896543210, 0xba7896543210, [0, 1, 2, 7, 8, 5, 6, 3, 4, 9]),
   (0xab7896543210, 0xab7896543210, [0, 2, 1, 8, 7, 6, 5, 4, 3, 9]),
   (0xba9867543210, 0xba9867543210, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9]),
   (0xab9867543210, 0xab9867543210, [0, 4, 3, 2, 1, 6, 5, 8, 7, 9]),
   (0xba8967543210, 0xba8967543210, [0, 3, 4, 1, 2, 7, 8, 5, 6, 9]),
   (0xab8967543210, 0xab8967543210, [0, 4, 3, 2, 1, 8, 7, 6, 5, 9]),
   (0xba9687543210, 0xba9768543210, [0, 5, 6, 1, 2, 3, 4, 7, 8, 9]),
   (0xab9687543210, 0xab9768543210, [0, 6, 5, 2, 1, 4, 3, 8, 7, 9]),
   (0xba6987543210, 0xba8769543210, [0, 7, 8, 1, 2, 3, 4, 5, 6, 9]),
   (0xab6987543210, 0xab8769543210, [0, 8, 7, 2, 1, 4, 3, 6, 5, 9]),
   (0xba8697543210, 0xba7968543210, [0, 5, 6, 1, 2, 7, 8, 3, 4, 9]),
   (0xab8697543210, 0xab7968543210, [0, 6, 5, 2, 1, 8, 7, 4, 3, 9]),
   (0xba6897543210, 0xba7869543210, [0, 7, 8, 1, 2, 5, 6, 3, 4, 9]),
   (0xab6897543210, 0xab7869543210, [0, 8, 7, 2, 1, 6, 5, 4, 3, 9]),
   (0xba9768543210, 0xba9687543210, [0, 3, 4, 5, 6, 1, 2, 7, 8, 9]),
   (0xab9768543210, 0xab9687543210, [0, 4, 3, 6, 5, 2, 1, 8, 7, 9]),
   (0xba7968543210, 0xba8697543210, [0, 3, 4, 7, 8, 1, 2, 5, 6, 9]),
   (0xab7968543210, 0xab8697543210, [0, 4, 3, 8, 7, 2, 1, 6, 5, 9]),
   (0xba9678543210, 0xba9678543210, [0, 5, 6, 3, 4, 1, 2, 7, 8, 9]),
   (0xab9678543210, 0xab9678543210, [0, 6, 5, 4, 3, 2, 1, 8, 7, 9]),
   (0xba6978543210, 0xba8679543210, [0, 7, 8, 3, 4, 1, 2, 5, 6, 9]),
   (0xab6978543210, 0xab8679543210, [0, 8, 7, 4, 3, 2, 1, 6, 5, 9]),
   (0xba7698543210, 0xba7698543210, [0, 5, 6, 7, 8, 1, 2, 3, 4, 9]),
   (0xab7698543210, 0xab7698543210, [0, 6, 5, 8, 7, 2, 1, 4, 3, 9]),
   (0xba6798543210, 0xba7689543210, [0, 7, 8, 5, 6, 1, 2, 3, 4, 9]),
   (0xab6798543210, 0xab7689543210, [0, 8, 7, 6, 5, 2, 1, 4, 3, 9]),
   (0xba8769543210, 0xba6987543210, [0, 3, 4, 5, 6, 7, 8, 1, 2, 9]),
   (0xab8769543210, 0xab6987543210, [0, 4, 3, 6, 5, 8, 7, 2, 1, 9]),
   (0xba7869543210, 0xba6897543210, [0, 3, 4, 7, 8, 5, 6, 1, 2, 9]),
   (0xab7869543210, 0xab6897543210, [0, 4, 3, 8, 7, 6, 5, 2, 1, 9]),
   (0xba8679543210, 0xba6978543210, [0, 5, 6, 3, 4, 7, 8, 1, 2, 9]),
   (0xab8679543210, 0xab6978543210, [0, 6, 5, 4, 3, 8, 7, 2, 1, 9]),
   (0xba6879543210, 0xba6879543210, [0, 7, 8, 3, 4, 5, 6, 1, 2, 9]),
   (0xab6879543210, 0xab6879543210, [0, 8, 7, 4, 3, 6, 5, 2, 1, 9]),
   (0xba7689543210, 0xba6798543210, [0, 5, 6, 7, 8, 3, 4, 1, 2, 9]),
   (0xab7689543210, 0xab6798543210, [0, 6, 5, 8, 7, 4, 3, 2, 1, 9]),
   (0xba6789543210, 0xba6789543210, [0, 7, 8, 5, 6, 3, 4, 1, 2, 9]),
   (0xab6789543210, 0xab6789543210, [0, 8, 7, 6, 5, 4, 3, 2, 1, 9])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5]),
   (0xb9a876543210, 0xb9a876543210, [0, 1, 2, 3, 5, 4]),
   (0xba8976543210, 0xba8976543210, [0, 1, 2, 4, 3, 5]),
   (0xb8a976543210, 0xb98a76543210, [0, 1, 2, 5, 3, 4]),
   (0xb98a76543210, 0xb8a976543210, [0, 1, 2, 4, 5, 3]),
   (0xb89a76543210, 0xb89a76543210, [0, 1, 2, 5, 4, 3]),
   (0xba9786543210, 0xba9786543210, [0, 1, 3, 2, 4, 5]),
   (0xb9a786543210, 0xb9a786543210, [0, 1, 3, 2, 5, 4]),
   (0xba7986543210, 0xba8796543210, [0, 1, 4, 2, 3, 5]),
   (0xb7a986543210, 0xb987a6543210, [0, 1, 5, 2, 3, 4]),
   (0xb97a86543210, 0xb8a796543210, [0, 1, 4, 2, 5, 3]),
   (0xb79a86543210, 0xb897a6543210, [0, 1, 5, 2, 4, 3]),
   (0xba8796543210, 0xba7986543210, [0, 1, 3, 4, 2, 5]),
   (0xb8a796543210, 0xb97a86543210, [0, 1, 3, 5, 2, 4]),
   (0xba7896543210, 0xba7896543210, [0, 1, 4, 3, 2, 5]),
   (0xb7a896543210, 0xb978a6543210, [0, 1, 5, 3, 2, 4]),
   (0xb87a96543210, 0xb87a96543210, [0, 1, 4, 5, 2, 3]),
   (0xb78a96543210, 0xb879a6543210, [0, 1, 5, 4, 2, 3]),
   (0xb987a6543210, 0xb7a986543210, [0, 1, 3, 4, 5, 2]),
   (0xb897a6543210, 0xb79a86543210, [0, 1, 3, 5, 4, 2]),
   (0xb978a6543210, 0xb7a896543210, [0, 1, 4, 3, 5, 2]),
   (0xb798a6543210, 0xb798a6543210, [0, 1, 5, 3, 4, 2]),
   (0xb879a6543210, 0xb78a96543210, [0, 1, 4, 5, 3, 2]),
   (0xb789a6543210, 0xb789a6543210, [0, 1, 5, 4, 3, 2]),
   (0xba9867543210, 0xba9867543210, [0, 2, 1, 3, 4, 5]),
   (0xb9a867543210, 0xb9a867543210, [0, 2, 1, 3, 5, 4]),
   (0xba8967543210, 0xba8967543210, [0, 2, 1, 4, 3, 5]),
   (0xb8a967543210, 0xb98a67543210, [0, 2, 1, 5, 3, 4]),
   (0xb98a67543210, 0xb8a967543210, [0, 2, 1, 4, 5, 3]),
   (0xb89a67543210, 0xb89a67543210, [0, 2, 1, 5, 4, 3]),
   (0xba9687543210, 0xba9768543210, [0, 3, 1, 2, 4, 5]),
   (0xb9a687543210, 0xb9a768543210, [0, 3, 1, 2, 5, 4]),
   (0xba6987543210, 0xba8769543210, [0, 4, 1, 2, 3, 5]),
   (0xb6a987543210, 0xb9876a543210, [0, 5, 1, 2, 3, 4]),
   (0xb96a87543210, 0xb8a769543210, [0, 4, 1, 2, 5, 3]),
   (0xb69a87543210, 0xb8976a543210, [0, 5, 1, 2, 4, 3]),
   (0xba8697543210, 0xba7968543210, [0, 3, 1, 4, 2, 5]),
   (0xb8a697543210, 0xb97a68543210, [0, 3, 1, 5, 2, 4]),
   (0xba6897543210, 0xba7869543210, [0, 4, 1, 3, 2, 5]),
   (0xb6a897543210, 0xb9786a543210, [0, 5, 1, 3, 2, 4]),
   (0xb86a97543210, 0xb87a69543210, [0, 4, 1, 5, 2, 3]),
   (0xb68a97543210, 0xb8796a543210, [0, 5, 1, 4, 2, 3]),
   (0xb986a7543210, 0xb7a968543210, [0, 3, 1, 4, 5, 2]),
   (0xb896a7543210, 0xb79a68543210, [0, 3, 1, 5, 4, 2]),
   (0xb968a7543210, 0xb7a869543210, [0, 4, 1, 3, 5, 2]),
   (0xb698a7543210, 0xb7986a543210, [0, 5, 1, 3, 4, 2]),
   (0xb869a7543210, 0xb78a69543210, [0, 4, 1, 5, 3, 2]),
   (0xb689a7543210, 0xb7896a543210, [0, 5, 1, 4, 3, 2]),
   (0xba9768543210, 0xba9687543210, [0, 2, 3, 1, 4, 5]),
   (0xb9a768543210, 0xb9a687543210, [0, 2, 3, 1, 5, 4]),
   (0xba7968543210, 0xba8697543210, [0, 2, 4, 1, 3, 5]),
   (0xb7a968543210, 0xb986a7543210, [0, 2, 5, 1, 3, 4]),
   (0xb97a68543210, 0xb8a697543210, [0, 2, 4, 1, 5, 3]),
   (0xb79a68543210, 0xb896a7543210, [0, 2, 5, 1, 4, 3]),
   (0xba9678543210, 0xba9678543210, [0, 3, 2, 1, 4, 5]),
   (0xb9a678543210, 0xb9a678543210, [0, 3, 2, 1, 5, 4]),
   (0xba6978543210, 0xba8679543210, [0, 4, 2, 1, 3, 5]),
   (0xb6a978543210, 0xb9867a543210, [0, 5, 2, 1, 3, 4]),
   (0xb96a78543210, 0xb8a679543210, [0, 4, 2, 1, 5, 3]),
   (0xb69a78543210, 0xb8967a543210, [0, 5, 2, 1, 4, 3]),
   (0xba7698543210, 0xba7698543210, [0, 3, 4, 1, 2, 5]),
   (0xb7a698543210, 0xb976a8543210, [0, 3, 5, 1, 2, 4]),
   (0xba6798543210, 0xba7689543210, [0, 4, 3, 1, 2, 5]),
   (0xb6a798543210, 0xb9768a543210, [0, 5, 3, 1, 2, 4]),
   (0xb76a98543210, 0xb876a9543210, [0, 4, 5, 1, 2, 3]),
   (0xb67a98543210, 0xb8769a543210, [0, 5, 4, 1, 2, 3]),
   (0xb976a8543210, 0xb7a698543210, [0, 3, 4, 1, 5, 2]),
   (0xb796a8543210, 0xb796a8543210, [0, 3, 5, 1, 4, 2]),
   (0xb967a8543210, 0xb7a689543210, [0, 4, 3, 1, 5, 2]),
   (0xb697a8543210, 0xb7968a543210, [0, 5, 3, 1, 4, 2]),
   (0xb769a8543210, 0xb786a9543210, [0, 4, 5, 1, 3, 2]),
   (0xb679a8543210, 0xb7869a543210, [0, 5, 4, 1, 3, 2]),
   (0xba8769543210, 0xba6987543210, [0, 2, 3, 4, 1, 5]),
   (0xb8a769543210, 0xb96a87543210, [0, 2, 3, 5, 1, 4]),
   (0xba7869543210, 0xba6897543210, [0, 2, 4, 3, 1, 5]),
   (0xb7a869543210, 0xb968a7543210, [0, 2, 5, 3, 1, 4]),
   (0xb87a69543210, 0xb86a97543210, [0, 2, 4, 5, 1, 3]),
   (0xb78a69543210, 0xb869a7543210, [0, 2, 5, 4, 1, 3]),
   (0xba8679543210, 0xba6978543210, [0, 3, 2, 4, 1, 5]),
   (0xb8a679543210, 0xb96a78543210, [0, 3, 2, 5, 1, 4]),
   (0xba6879543210, 0xba6879543210, [0, 4, 2, 3, 1, 5]),
   (0xb6a879543210, 0xb9687a543210, [0, 5, 2, 3, 1, 4]),
   (0xb86a79543210, 0xb86a79543210, [0, 4, 2, 5, 1, 3]),
   (0xb68a79543210, 0xb8697a543210, [0, 5, 2, 4, 1, 3]),
   (0xba7689543210, 0xba6798543210, [0, 3, 4, 2, 1, 5]),
   (0xb7a689543210, 0xb967a8543210, [0, 3, 5, 2, 1, 4]),
   (0xba6789543210, 0xba6789543210, [0, 4, 3, 2, 1, 5]),
   (0xb6a789543210, 0xb9678a543210, [0, 5, 3, 2, 1, 4]),
   (0xb76a89543210, 0xb867a9543210, [0, 4, 5, 2, 1, 3]),
   (0xb67a89543210, 0xb8679a543210, [0, 5, 4, 2, 1, 3]),
   (0xb876a9543210, 0xb76a98543210, [0, 3, 4, 5, 1, 2]),
   (0xb786a9543210, 0xb769a8543210, [0, 3, 5, 4, 1, 2]),
   (0xb867a9543210, 0xb76a89543210, [0, 4, 3, 5, 1, 2]),
   (0xb687a9543210, 0xb7698a543210, [0, 5, 3, 4, 1, 2]),
   (0xb768a9543210, 0xb768a9543210, [0, 4, 5, 3, 1, 2]),
   (0xb678a9543210, 0xb7689a543210, [0, 5, 4, 3, 1, 2]),
   (0xb9876a543210, 0xb6a987543210, [0, 2, 3, 4, 5, 1]),
   (0xb8976a543210, 0xb69a87543210, [0, 2, 3, 5, 4, 1]),
   (0xb9786a543210, 0xb6a897543210, [0, 2, 4, 3, 5, 1]),
   (0xb7986a543210, 0xb698a7543210, [0, 2, 5, 3, 4, 1]),
   (0xb8796a543210, 0xb68a97543210, [0, 2, 4, 5, 3, 1]),
   (0xb7896a543210, 0xb689a7543210, [0, 2, 5, 4, 3, 1]),
   (0xb9867a543210, 0xb6a978543210, [0, 3, 2, 4, 5, 1]),
   (0xb8967a543210, 0xb69a78543210, [0, 3, 2, 5, 4, 1]),
   (0xb9687a543210, 0xb6a879543210, [0, 4, 2, 3, 5, 1]),
   (0xb6987a543210, 0xb6987a543210, [0, 5, 2, 3, 4, 1]),
   (0xb8697a543210, 0xb68a79543210, [0, 4, 2, 5, 3, 1]),
   (0xb6897a543210, 0xb6897a543210, [0, 5, 2, 4, 3, 1]),
   (0xb9768a543210, 0xb6a798543210, [0, 3, 4, 2, 5, 1]),
   (0xb7968a543210, 0xb697a8543210, [0, 3, 5, 2, 4, 1]),
   (0xb9678a543210, 0xb6a789543210, [0, 4, 3, 2, 5, 1]),
   (0xb6978a543210, 0xb6978a543210, [0, 5, 3, 2, 4, 1]),
   (0xb7698a543210, 0xb687a9543210, [0, 4, 5, 2, 3, 1]),
   (0xb6798a543210, 0xb6879a543210, [0, 5, 4, 2, 3, 1]),
   (0xb8769a543210, 0xb67a98543210, [0, 3, 4, 5, 2, 1]),
   (0xb7869a543210, 0xb679a8543210, [0, 3, 5, 4, 2, 1]),
   (0xb8679a543210, 0xb67a89543210, [0, 4, 3, 5, 2, 1]),
   (0xb6879a543210, 0xb6798a543210, [0, 5, 3, 4, 2, 1]),
   (0xb7689a543210, 0xb678a9543210, [0, 4, 5, 3, 2, 1]),
   (0xb6789a543210, 0xb6789a543210, [0, 5, 4, 3, 2, 1])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
   (0xb9a876543210, 0xb9a876543210, [0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9]),
   (0xba9786543210, 0xba9786543210, [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10]),
   (0xb9a786543210, 0xb9a786543210, [0, 1, 2, 7, 6, 8, 4, 3, 5, 10, 9]),
   (0xb87a96543210, 0xb87a96543210, [1, 0, 2, 3, 6, 9, 4, 7, 10, 5, 8]),
   (0xb78a96543210, 0xb879a6543210, [1, 0, 2, 4, 7, 10, 3, 6, 9, 5, 8]),
   (0xb879a6543210, 0xb78a96543210, [1, 0, 2, 6, 3, 9, 7, 4, 10, 8, 5]),
   (0xb789a6543210, 0xb789a6543210, [1, 0, 2, 7, 4, 10, 6, 3, 9, 8, 5])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
   (0xab9876543210, 0xab9876543210, [0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9]),
   (0xb9a876543210, 0xb9a876543210, [0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10]),
   (0x9ba876543210, 0xa9b876543210, [0, 1, 4, 2, 3, 7, 5, 6, 10, 8, 9]),
   (0xa9b876543210, 0x9ba876543210, [0, 1, 3, 4, 2, 6, 7, 5, 9, 10, 8]),
   (0x9ab876543210, 0x9ab876543210, [0, 1, 4, 3, 2, 7, 6, 5, 10, 9, 8]),
   (0xba9786543210, 0xba9786543210, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
   (0xab9786543210, 0xab9786543210, [0, 1, 2, 4, 3, 8, 10, 9, 5, 7, 6]),
   (0xb9a786543210, 0xb9a786543210, [0, 1, 3, 2, 4, 9, 8, 10, 6, 5, 7]),
   (0x9ba786543210, 0xa9b786543210, [0, 1, 4, 2, 3, 10, 8, 9, 7, 5, 6]),
   (0xa9b786543210, 0x9ba786543210, [0, 1, 3, 4, 2, 9, 10, 8, 6, 7, 5]),
   (0x9ab786543210, 0x9ab786543210, [0, 1, 4, 3, 2, 10, 9, 8, 7, 6, 5]),
   (0xba9867543210, 0xba9867543210, [0, 1, 5, 6, 7, 2, 3, 4, 8, 9, 10]),
   (0xab9867543210, 0xab9867543210, [0, 1, 5, 7, 6, 2, 4, 3, 8, 10, 9]),
   (0xb9a867543210, 0xb9a867543210, [0, 1, 6, 5, 7, 3, 2, 4, 9, 8, 10]),
   (0x9ba867543210, 0xa9b867543210, [0, 1, 7, 5, 6, 4, 2, 3, 10, 8, 9]),
   (0xa9b867543210, 0x9ba867543210, [0, 1, 6, 7, 5, 3, 4, 2, 9, 10, 8]),
   (0x9ab867543210, 0x9ab867543210, [0, 1, 7, 6, 5, 4, 3, 2, 10, 9, 8]),
   (0xba9687543210, 0xba9768543210, [0, 1, 8, 9, 10, 2, 3, 4, 5, 6, 7]),
   (0xab9687543210, 0xab9768543210, [0, 1, 8, 10, 9, 2, 4, 3, 5, 7, 6]),
   (0xb9a687543210, 0xb9a768543210, [0, 1, 9, 8, 10, 3, 2, 4, 6, 5, 7]),
   (0x9ba687543210, 0xa9b768543210, [0, 1, 10, 8, 9, 4, 2, 3, 7, 5, 6]),
   (0xa9b687543210, 0x9ba768543210, [0, 1, 9, 10, 8, 3, 4, 2, 6, 7, 5]),
   (0x9ab687543210, 0x9ab768543210, [0, 1, 10, 9, 8, 4, 3, 2, 7, 6, 5]),
   (0xba9768543210, 0xba9687543210, [0, 1, 5, 6, 7, 8, 9, 10, 2, 3, 4]),
   (0xab9768543210, 0xab9687543210, [0, 1, 5, 7, 6, 8, 10, 9, 2, 4, 3]),
   (0xb9a768543210, 0xb9a687543210, [0, 1, 6, 5, 7, 9, 8, 10, 3, 2, 4]),
   (0x9ba768543210, 0xa9b687543210, [0, 1, 7, 5, 6, 10, 8, 9, 4, 2, 3]),
   (0xa9b768543210, 0x9ba687543210, [0, 1, 6, 7, 5, 9, 10, 8, 3, 4, 2]),
   (0x9ab768543210, 0x9ab687543210, [0, 1, 7, 6, 5, 10, 9, 8, 4, 3, 2]),
   (0xba9678543210, 0xba9678543210, [0, 1, 8, 9, 10, 5, 6, 7, 2, 3, 4]),
   (0xab9678543210, 0xab9678543210, [0, 1, 8, 10, 9, 5, 7, 6, 2, 4, 3]),
   (0xb9a678543210, 0xb9a678543210, [0, 1, 9, 8, 10, 6, 5, 7, 3, 2, 4]),
   (0x9ba678543210, 0xa9b678543210, [0, 1, 10, 8, 9, 7, 5, 6, 4, 2, 3]),
   (0xa9b678543210, 0x9ba678543210, [0, 1, 9, 10, 8, 6, 7, 5, 3, 4, 2]),
   (0x9ab678543210, 0x9ab678543210, [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 2]),
   (0x876ba9543210, 0x876ba9543210, [1, 0, 2, 5, 8, 3, 6, 9, 4, 7, 10]),
   (0x786ba9543210, 0x876ab9543210, [1, 0, 2, 5, 8, 4, 7, 10, 3, 6, 9]),
   (0x867ba9543210, 0x876b9a543210, [1, 0, 3, 6, 9, 2, 5, 8, 4, 7, 10]),
   (0x687ba9543210, 0x876a9b543210, [1, 0, 4, 7, 10, 2, 5, 8, 3, 6, 9]),
   (0x768ba9543210, 0x8769ba543210, [1, 0, 3, 6, 9, 4, 7, 10, 2, 5, 8]),
   (0x678ba9543210, 0x8769ab543210, [1, 0, 4, 7, 10, 3, 6, 9, 2, 5, 8]),
   (0x876ab9543210, 0x786ba9543210, [1, 0, 2, 8, 5, 3, 9, 6, 4, 10, 7]),
   (0x786ab9543210, 0x786ab9543210, [1, 0, 2, 8, 5, 4, 10, 7, 3, 9, 6]),
   (0x867ab9543210, 0x786b9a543210, [1, 0, 3, 9, 6, 2, 8, 5, 4, 10, 7]),
   (0x687ab9543210, 0x786a9b543210, [1, 0, 4, 10, 7, 2, 8, 5, 3, 9, 6]),
   (0x768ab9543210, 0x7869ba543210, [1, 0, 3, 9, 6, 4, 10, 7, 2, 8, 5]),
   (0x678ab9543210, 0x7869ab543210, [1, 0, 4, 10, 7, 3, 9, 6, 2, 8, 5]),
   (0x876b9a543210, 0x867ba9543210, [1, 0, 5, 2, 8, 6, 3, 9, 7, 4, 10]),
   (0x786b9a543210, 0x867ab9543210, [1, 0, 5, 2, 8, 7, 4, 10, 6, 3, 9]),
   (0x867b9a543210, 0x867b9a543210, [1, 0, 6, 3, 9, 5, 2, 8, 7, 4, 10]),
   (0x687b9a543210, 0x867a9b543210, [1, 0, 7, 4, 10, 5, 2, 8, 6, 3, 9]),
   (0x768b9a543210, 0x8679ba543210, [1, 0, 6, 3, 9, 7, 4, 10, 5, 2, 8]),
   (0x678b9a543210, 0x8679ab543210, [1, 0, 7, 4, 10, 6, 3, 9, 5, 2, 8]),
   (0x8769ba543210, 0x768ba9543210, [1, 0, 8, 2, 5, 9, 3, 6, 10, 4, 7]),
   (0x7869ba543210, 0x768ab9543210, [1, 0, 8, 2, 5, 10, 4, 7, 9, 3, 6]),
   (0x8679ba543210, 0x768b9a543210, [1, 0, 9, 3, 6, 8, 2, 5, 10, 4, 7]),
   (0x6879ba543210, 0x768a9b543210, [1, 0, 10, 4, 7, 8, 2, 5, 9, 3, 6]),
   (0x7689ba543210, 0x7689ba543210, [1, 0, 9, 3, 6, 10, 4, 7, 8, 2, 5]),
   (0x6789ba543210, 0x7689ab543210, [1, 0, 10, 4, 7, 9, 3, 6, 8, 2, 5]),
   (0x876a9b543210, 0x687ba9543210, [1, 0, 5, 8, 2, 6, 9, 3, 7, 10, 4]),
   (0x786a9b543210, 0x687ab9543210, [1, 0, 5, 8, 2, 7, 10, 4, 6, 9, 3]),
   (0x867a9b543210, 0x687b9a543210, [1, 0, 6, 9, 3, 5, 8, 2, 7, 10, 4]),
   (0x687a9b543210, 0x687a9b543210, [1, 0, 7, 10, 4, 5, 8, 2, 6, 9, 3]),
   (0x768a9b543210, 0x6879ba543210, [1, 0, 6, 9, 3, 7, 10, 4, 5, 8, 2]),
   (0x678a9b543210, 0x6879ab543210, [1, 0, 7, 10, 4, 6, 9, 3, 5, 8, 2]),
   (0x8769ab543210, 0x678ba9543210, [1, 0, 8, 5, 2, 9, 6, 3, 10, 7, 4]),
   (0x7869ab543210, 0x678ab9543210, [1, 0, 8, 5, 2, 10, 7, 4, 9, 6, 3]),
   (0x8679ab543210, 0x678b9a543210, [1, 0, 9, 6, 3, 8, 5, 2, 10, 7, 4]),
   (0x6879ab543210, 0x678a9b543210, [1, 0, 10, 7, 4, 8, 5, 2, 9, 6, 3]),
   (0x7689ab543210, 0x6789ba543210, [1, 0, 9, 6, 3, 10, 7, 4, 8, 5, 2]),
   (0x6789ab543210, 0x6789ab543210, [1, 0, 10, 7, 4, 9, 6, 3, 8, 5, 2])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7]),
   (0xab9876543210, 0xab9876543210, [0, 1, 2, 4, 3, 5, 7, 6]),
   (0xb9a876543210, 0xb9a876543210, [0, 1, 3, 2, 4, 6, 5, 7]),
   (0x9ba876543210, 0xa9b876543210, [0, 1, 4, 2, 3, 7, 5, 6]),
   (0xa9b876543210, 0x9ba876543210, [0, 1, 3, 4, 2, 6, 7, 5]),
   (0x9ab876543210, 0x9ab876543210, [0, 1, 4, 3, 2, 7, 6, 5]),
   (0xba9786543210, 0xba9786543210, [0, 1, 5, 6, 7, 2, 3, 4]),
   (0xab9786543210, 0xab9786543210, [0, 1, 5, 7, 6, 2, 4, 3]),
   (0xb9a786543210, 0xb9a786543210, [0, 1, 6, 5, 7, 3, 2, 4]),
   (0x9ba786543210, 0xa9b786543210, [0, 1, 7, 5, 6, 4, 2, 3]),
   (0xa9b786543210, 0x9ba786543210, [0, 1, 6, 7, 5, 3, 4, 2]),
   (0x9ab786543210, 0x9ab786543210, [0, 1, 7, 6, 5, 4, 3, 2])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
   (0xb87a96543210, 0xb87a96543210, [1, 0, 2, 3, 5, 4, 6, 8, 7]),
   (0xab9867543210, 0xab9867543210, [0, 2, 1, 4, 3, 5, 7, 6, 8]),
   (0xa86b97543210, 0x8b7a69543210, [1, 2, 0, 5, 3, 4, 8, 6, 7]),
   (0x8b7a69543210, 0xa86b97543210, [2, 0, 1, 4, 5, 3, 7, 8, 6]),
   (0x8a6b79543210, 0x8a6b79543210, [2, 1, 0, 5, 4, 3, 8, 7, 6])],
  [(0xba9876543210, 0xba9876543210, [0, 1, 2, 3, 4, 5, 6]),
   (0xb9a786543210, 0xb9a786543210, [0, 1, 3, 2, 4, 6, 5]),
   (0xb87a96543210, 0xb87a96543210, [1, 0, 2, 3, 4, 6, 5]),
   (0xb789a6543210, 0xb789a6543210, [1, 0, 3, 2, 4, 5, 6]),
   (0xab9867543210, 0xab9867543210, [0, 2, 1, 3, 5, 4, 6]),
   (0xa9b687543210, 0x9ba768543210, [0, 3, 1, 2, 6, 4, 5]),
   (0xa86b97543210, 0x8b7a69543210, [1, 2, 0, 3, 6, 4, 5]),
   (0xa689b7543210, 0x7b896a543210, [1, 3, 0, 2, 5, 4, 6]),
   (0x9ba768543210, 0xa9b687543210, [0, 2, 3, 1, 5, 6, 4]),
   (0x9ab678543210, 0x9ab678543210, [0, 3, 2, 1, 6, 5, 4]),
   (0x976ba8543210, 0x87b6a9543210, [1, 2, 3, 0, 6, 5, 4]),
   (0x967ab8543210, 0x78b69a543210, [1, 3, 2, 0, 5, 6, 4]),
   (0x8b7a69543210, 0xa86b97543210, [2, 0, 1, 3, 5, 6, 4]),
   (0x8a6b79543210, 0x8a6b79543210, [2, 1, 0, 3, 6, 5, 4]),
   (0x87b6a9543210, 0x976ba8543210, [3, 0, 1, 2, 6, 5, 4]),
   (0x86a7b9543210, 0x796b8a543210, [3, 1, 0, 2, 5, 6, 4]),
   (0x7b896a543210, 0xa689b7543210, [2, 0, 3, 1, 5, 4, 6]),
   (0x796b8a543210, 0x86a7b9543210, [2, 1, 3, 0, 6, 4, 5]),
   (0x78b69a543210, 0x967ab8543210, [3, 0, 2, 1, 6, 4, 5]),
   (0x7698ba543210, 0x7698ba543210, [3, 1, 2, 0, 5, 4, 6]),
   (0x6a897b543210, 0x6a897b543210, [2, 3, 0, 1, 4, 5, 6]),
   (0x697a8b543210, 0x68a79b543210, [2, 3, 1, 0, 4, 6, 5]),
   (0x68a79b543210, 0x697a8b543210, [3, 2, 0, 1, 4, 6, 5]),
   (0x6798ab543210, 0x6798ab543210, [3, 2, 1, 0, 4, 5, 6])]
]

private def automorphisms (i : Nat) : List (Nat × Nat × List Nat) := automorphismData[i]?.getD []

private def orbitCodes : Array (Array Nat) := #[
  #[  ],
  #[ 0x102000068d0000102183060c0408102040810204081020408102000000002040810000000000060c0000102020408100001020000000,
    0x10202040811830102183060c040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x68d000060c183060c000040800000000000408183060c000000002040810000000000060c0c1830602040810c183060c18306,
    0x60c0204081183060c183060c00000000204081183060c183060c02040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x1020000c990000102183060c04081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x102183060c1830102183060c040810204081020408102040810200000000e1c387183060c183060c0e1c1020e1c3870e1c1020e1c387,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0xc181020c183060c181020c1830604081020408102040810204081020c1830602040810c183060c183060c1810202040810c181020c18306,
    0x10202040811830102183060c040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x10200000000000102183060c0408102040810204081020408102000000000000000000000000060c0000102000000000001020000000,
    0x102183060c1830102183060c04081020408102040810204081020000000000060c183060c183060c000010200000001830102183060c,
    0x60c183060c000040800000000000408183060c000000000000000000000000060c0c183060c183060c183060c18306,
    0x60c183060c183060c183060c0000000183060c183060c183060c0000000000060c183060c183060c00000000000000183060c183060c,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x10200000000000102183060c04081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x102183060c1830102183060c04081020408102040810204081020000000000060c183060c183060c000010200000001830102183060c,
    0xc181020c183060c181020c1830604081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x102183060c1830102183060c04081020408102040810204081020000000000060c183060c183060c000010200000001830102183060c,
    0xc183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306,
    0x60c183060c183060c183060c0000408183060c1830408183060c0000000000060c183060c183060c0c183060c183060c183060c18306,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0xc181020c183060c181020c1830604081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x102183060c1830102183060c04081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x68d000060c183060c000000000000000000000183060c000000002040810000000000060c0000000020408100000000000000,
    0x60c0204081183060c183060c00000000204081183060c183060c02040810204081020408102040810204081020408102040810204081,
    0x68d000060c183060c000000000000000000000183060c000000002040810000000000060c0c1830602040810c183060c18306,
    0x60c0204081183060c183060c00000000204081183060c183060c02040810204081020408102040810204081020408102040810204081,
    0x60c183060c000000000000000000000183060c0c183060c183060c183060c183060c183060c183060c183060c18306,
    0x60c183060c183060c183060c0000000183060c183060c183060c0000000000060c183060c183060c00000000e1c387183060c183060c,
    0xc99000060c183060c0c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306,
    0x60c183060c183060c183060c0000000183060c183060c183060c00000000e1c387183060c183060c0e1c3870e1c3870e1c3870e1c387,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0xc183060c183060c183060c183060c183060c183060c183060c183060c1830602040810c183060c183060c1830602040810c183060c18306,
    0x60c0204081183060c183060c00000000204081183060c183060c02040810204081020408102040810204081020408102040810204081,
    0xc183060c183060c183060c183060c183060c183060c183060c183060c1830602040810c183060c183060c1830602040810c183060c18306,
    0x60c0204081183060c183060c0c1830602040810c183060c1830602040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x102000068d0000102183060c0408102040810204081020408102000000002040810000000000060c0000102020408100001020000000,
    0x10202040811830102183060c040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0x68d000060c183060c000040800000000000408183060c000000002040810000000000060c0c1830602040810c183060c18306,
    0x60c0204081183060c183060c00000000204081183060c183060c02040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x1020000c990000102183060c04081020408102040810204081020c183060c183060c183060c183060c181020c183060c181020c18306,
    0x102183060c1830102183060c040810204081020408102040810200000000e1c387183060c183060c0e1c1020e1c3870e1c1020e1c387,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204081020204081040810204081020408102020408104081020408102,
    0x408102020408104081020408102040810202040810408102040810202040810204081020408102040810204081020408102040810204081,
    0xc181020c183060c181020c1830604081020408102040810204081020c1830602040810c183060c183060c1810202040810c181020c18306,
    0x10202040811830102183060c040810202040810408102040810202040810204081020408102040810204081020408102040810204081 ],
  #[ 0x60c183060c0000285183060c0000000000060c081020408102040000081183060c020408102040810000000000060c00000810000000,
    0x81183060c02040810204081081020408102040810081081020402040810204081020408102040810204081020408102040810204081,
    0x60c183060c0000000183060c0000000000060c0810204081020404081020408102040810204081020408102040810204081020408102,
    0x60c183060c0810204081020408102040810204081020408102040000183183060c060c183060c1830810204081020408101830810204,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204080810408102020408102040810408102040810204080810408102,
    0x81183060c02040810204081081020408102040810081081020402040810204081020408102040810204081020408102040810204081,
    0x60c183060c0000285183060c0000000000060c081020408102040000081183060c020408102040810000000000060c00000810000000,
    0x81183060c02040810204081081020408102040810081081020402040810204081020408102040810204081020408102040810204081,
    0x60c183060c0000000183060c0000000000060c0810204081020404081020408102040810204081020408102040810204081020408102,
    0x60c183060c0810204081020408102040810204081020408102040000183183060c060c183060c1830810204081020408101830810204,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810204081020408102040810204081020408102040810204080810408102020408102040810408102040810204080810408102,
    0x81183060c02040810204081081020408102040810081081020402040810204081020408102040810204081020408102040810204081 ],
  #[ 0xc180c183060408102040810202040810204081020408102040810000c180c18306040810204081020000c180c183060000c180000000 ],
  #[ 0x2040810204081000000000000000000000000000000000000000000020408102040810010000001000000100000010000,
    0x100000010000001000000100000810204081020404081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x2040810204081000000000000000000000000000000100000010000020408102040810408102040810204081020408102,
    0x2040810204081000000000000000000000000000004081020408102020408102040810408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x2040810204081040810204081020408102040810204081020408102020408102040810408102040810204081020408102,
    0x1000000100000010000001000008102040810204081020408102040810204081020408102040810204,
    0x10000001000000100000010000081020408102040810204081020408102040810204081020408102040810204081020404081020408102,
    0x1000000100000010000001000008102040810204081020408102040408102040810204081020408102,
    0x10000001000000100000010000081020408102040810204081020408102040810204040810204081020408102040810204081020408102,
    0x4081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102,
    0x40810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x4081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x810204081020402040810204081081020408102040810204081020408102040810204020408102040810810204081020408102040810204,
    0x810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020404081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x810204081020402040810204081081020408102040810204081020408102040810204020408102040810408102040810204081020408102,
    0x2040810204081001000000100000010000001000004081020408102020408102040810408102040810204081020408102,
    0x10000001000000100000010000081020408102040408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x10000001000002040810204081040810204081020408102040810204081020408102020408102040810408102040810204081020408102 ],
  #[ 0x2040810204081009000000900004891224183060c00000000408102020408102040810000000040810200900000090000,
    0x40810200000001a3468d00900000408102183060c183060c04081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x40810202040810204081183060c0408102183060c183060c04081020408102020408102040810408102040810204081020408102,
    0x90000009000002040810204081489122448912244891224183060c0c183060c18306020408102040810c183060c183060c183060c18306,
    0x90000009000048912241a3468d4891224183060c183060c183060c000000010204080090000009000048912241020408183060c183060c,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x183060c02040810204081183060c183060c183060c183060c000000000e800002040810204081183060c183060c183060c183060c,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0xc183060c183060c183060c183060c183060c183060c183060c183060c1830604081020c183060c183060c1830604081020c183060c18306,
    0x4891224040810248912243264c9948912240408102183060c183060c04081020408102040810204081020408102040810204081020408102,
    0x9000000900000e1c3870e1c387183060c183060c183060c183060c0e1c38704081020e1c3870e1c3870e1c38704081020e1c3870e1c387,
    0x900000408102183060c183060c183060c0408102183060c183060c04081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810202040810204081040810204081020408102040810204081020408102020408102040810408102040810204081020408102,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102040810202040810204081040810204081020408102040810204081020408102020408102040810408102040810204081020408102,
    0xc183060c18306020408102040810c183060c183060c183060c183060c183060408102020408102040810c1830604081020c183060c18306,
    0xc1830604081020c183060c183060c1830604081020c183060c1830604081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x90000040810202040810204081183060c0408102183060c183060c04081020408102020408102040810408102040810204081020408102 ],
  #[ 0x20408102040810000000000000000000000c1830600000000408102020408102040810000000040810200000000000000,
    0x40810200000000e1c387000000004081020c183060c1830604081020408102040810204081020408102040810204081020408102,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x408102020408102040810c1830604081020c183060c1830604081020408102020408102040810408102040810204081020408102 ],
  #[ 0x4102000400004041020404102020408102040810204081020408100001020000000040810204081020004000000400000041020004000,
    0x4000000400000040000004000020408102040810204081020408100000000000000000000000000000004000000400000040000004000,
    0x408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102,
    0x102000000004081020408102000000000000000000102000000000001020000000040810204081020000000000000000001020000000,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x404102040410204041020404102020408102040810204081020408104081020408102040810204081020404102040410204041020404102,
    0x4102000400004041020404102020408102040810204081020408100001020000000040810204081020004000000400000041020004000 ],
  #[ 0xc204060c1830000204000c000080c204060c1830810204080c2040008a140204081000801400080000008204020408100082040008000,
    0x8204020408100082040008000080820402040810808204080820402040810204081020408102040810204081020408102040810204081 ]
]

private def orbitCode (i n : Nat) : Nat :=
  (((orbitCodes[i]?.getD #[])[n / 64]?.getD 0) >>> (7 * (n % 64))) &&& 127

private def orbitOk (i n : Nat) : Bool := orbitCode i n == 0

private def prefixCodes : Array (Array Nat) := #[
  #[  ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xffff,
    0xfffcffff,
    0xffc0fff0fffcffff,
    0xc000f000fc00ff00ffc0fff0fffcffff,
    0xc000f000fc00ff00ffc0fff0fffc0000c000f000fc00ff00ffc0fff0fffcffff,
    0xc000f000fc00cf00ffc0000000000000c000f000fc00f000ffc0fff000000000c000f000fc00ff00ffc0fff0fffc0000c000f000fc00cf00ffc0fff0fffcffff,
    0xc0000000000000000000000000000000c000f000000000000000000000000000c000c000fc0000000000000000000000c0000000fc00cf000000000000000000c000f000fc00cf00ffc0000000000000c000f000fc00f000ffc0fff000000000c000f000fc00ff00ffc0fff0fffc0000c000f000fc00cf00ffc0fff0fffcffff,
    0xc0000000000000000000000000000000c000f000000000000000000000000000c000c000fc0000000000000000000000c0000000fc00cf000000000000000000c000f000fc00cf00ffc0000000000000c000f000fc00f000ffc0fff000000000c000f000fc00ff00ffc0fff0fffc0000c000f000fc00cf00ffc0fff0fffcffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000f0000000ccc000000000000000000000000000000000000000000000c000f00000000000fcc0cfc0f0fc0000c000000000000000ccc00000f0fcc0cf,
    0xc0000000000000000000000000000000c000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000f000f0000000fcc0000000000000c000f000fc00f000ffc0fff000000000c000f00000000000fcc0fff0f0fc0000c000f00000000000fcc0fff0f0fcf0ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000c000c000fc0000000000000000000000c0000000fc00cf000000000000000000c0000000fc00cf00cfc000000000000000000000000000000000000000000000c000f000fc00ff00ffc0cfc0fffc0000c0000000fc00cf00cfc00000fffccfcfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000f0000000ccc000000000000000000000000000000000000000000000c000f00000000000fcc0cfc0f0fc0000c000000000000000ccc00000f0fcc0cf,
    0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000f0000000ccc000000000000000000000000000000000000000000000c000f00000000000fcc0cfc0f0fc0000c000000000000000ccc00000f0fcc0cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000c000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000f000f0000000fcc0000000000000c000f000fc00f000ffc0fff000000000c000f00000000000fcc0fff0f0fc0000c000f00000000000fcc0fff0f0fcf0ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000c000c000fc0000000000000000000000c0000000fc00cf000000000000000000c0000000fc00cf00cfc000000000000000000000000000000000000000000000c000f000fc00ff00ffc0cfc0fffc0000c0000000fc00cf00cfc00000fffccfcfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000f0000000ccc000000000000000000000000000000000000000000000c000f00000000000fcc0cfc0f0fc0000c000000000000000ccc00000f0fcc0cf ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xfcff,
    0xc0f0fccf,
    0xc0f0fc00c000fccf,
    0xc0000000c0000000c0f0fc00c000fccf,
    0xc0000000c0000000c0f0fc0000000000c000000000000000c0c0fc00c000fccf,
    0xc000000000000000000000000000000000000000000000000000000000000000c0000000c0000000c0f0fc0000000000c000000000000000c0c0fc00c000fccf,
    0xc000000000000000000000000000000000000000000000000000000000000000c0000000c0000000c0f0fc0000000000c000000000000000c0c0fc00c000fccfc000000000000000000000000000000000000000000000000000000000000000c0000000c0000000c0f0fc0000000000c000000000000000c0c0fc00c000fccf ],
  #[ 0x1,
    0x3,
    0xf,
    0xcf,
    0xc0cf,
    0xc000c0cf,
    0xc0000000c000c0cf ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xffff,
    0xffffffff,
    0xffffffffffbbbbbb,
    0xffffffffbbbb0000ffffffffff00bbbb,
    0xffbbffffbb000000ffffbbbb00000000ffffffffbbbb0000ffffffffff00bbbb,
    0xff00000000000000ffff000000000000ffffff0000000000ffffffff00000000ffbbffffbb000000ffffbbbb00000000ffffffffbbbb0000ffffffffff00bbbb,
    0xff00000000000000ffff000000000000ffffff0000000000ffffffff00000000bbbb000000000000ffffbbbb00000000bbbb000000000000ffffbbbb00000000ff000000000000000000000000000000ffffff0000000000ff00ffff00000000ff00ffffbb0000000000000000000000ffffffffbbbb0000ff00ffffff00bbbb,
    0xbb000000000000000000000000000000bbbb000000000000ff00bbbb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000ffff000000000000ffffff0000000000ffffffff00000000bbbb000000000000ffffbbbb00000000bbbb000000000000ffffbbbb00000000ff000000000000000000000000000000ffffff0000000000ff00ffff00000000ff00ffffbb0000000000000000000000ffffffffbbbb0000ff00ffffff00bbbb ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xfffb,
    0xfffbfbbb,
    0xfff0bb00fbbbf0bb,
    0xfbf0b000fbbb0000ff00bb00f000f0bb,
    0xf0000000fb000000bb00000000000000fbf0b000f0bb0000ff00bb00f000f0bb,
    0xf0000000fb000000bb00000000000000bb000000f0bb0000bb00000000000000f0000000000000000000000000000000f0f0b00000000000ff00bb00f000f0bb,
    0xb000000000000000bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000fb0000000000000000000000bb000000f0bb0000bb00000000000000f0000000000000000000000000000000f0f0b00000000000ff00bb00f000f0bb,
    0xb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000fb0000000000000000000000bb000000f0bb0000bb00000000000000f0000000000000000000000000000000f0f0b00000000000ff00bb00f000f0bb ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xffff,
    0xfff0ffff,
    0xfff0fff0f000f0ff,
    0xf0f0f00000000000ff00fff0f000f0ff,
    0xf0000000000000000000000000000000f0f0f00000000000ff00fff0f000f0ff ],
  #[ 0x1,
    0x3,
    0xf,
    0xff,
    0xffff,
    0xffffffff,
    0xffbbffcfffffffff,
    0xffbbffcfffffffff8b000000cf00bb8b,
    0xcf00ffcfcf00ffcf0000000000000000bbbb0000ffffbbbb8b000000cf00bb8b,
    0x8b000000cf00bb8b000000000000000000000000000000000000000000000000cf00ffcfcf00ffcf0000000000000000bbbb0000ffffbbbb8b000000cf00bb8b ],
  #[ 0x1,
    0x3,
    0xf,
    0xeb,
    0x80eb,
    0x80eb808b,
    0x80cb000080ab808b,
    0x808b00000000000080cb000080ab808b ]
]

private def prefixOk (i depth key : Nat) : Bool := ((prefixCodes[i]?.getD #[])[depth]?.getD 0).testBit key

private def word : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.bit b (word bs)

private lemma word_lt (bs : List Bool) : word bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [word,Nat.bit,List.length_cons,pow_succ] <;> omega

private lemma word_testBit (bs : List Bool) (j : Nat) :
    (word bs).testBit j = bs[j]?.getD false := by
  induction bs generalizing j with
  | nil => simp [word]
  | cons b bs ih =>
    cases j with
    | zero => simp [word,Nat.testBit_bit_zero]
    | succ j => simpa [word,Nat.testBit_bit_succ] using ih j

private def relabelKey (i code n : Nat) : Nat :=
  word (((automorphisms i)[code]?.getD (0,0,[])).2.2.map n.testBit)

private def verifyPrefixes (i n : Nat) : Bool :=
  (List.range ((outerLines i).length + 1)).all (fun d => prefixOk i d (n % (2 ^ d)))

private def verifyOrbit (i n : Nat) : Bool :=
  if orbitOk i n then verifyPrefixes i n
  else orbitCode i n < (automorphisms i).length && relabelKey i (orbitCode i n) n < n

private def OrbitValid : Prop :=
  ∀ i < profiles.length, 0 < i → ∀ n < 2 ^ (outerLines i).length, verifyOrbit i n = true

private def orbitChunk (i base len : Nat) : Bool :=
  (List.range' base len).all (verifyOrbit i)

private lemma verifyOrbit_of_chunk {i base len n : Nat} (hc : orbitChunk i base len = true)
    (hl : base ≤ n) (hh : n < base+len) : verifyOrbit i n = true :=
  List.all_eq_true.mp hc n (List.mem_range'_1.mpr ⟨hl,hh⟩)

private lemma moveMask_spec (w m j : Nat) :
    (moveMask w m).testBit j = true ↔
      ∃ a ∈ List.range 12, m.testBit a = true ∧ pos w a = j :=
  moveMask_bits w m j (List.range 12)

private theorem moveMask_or (w m n : Nat) :
    moveMask w (m ||| n) = moveMask w m ||| moveMask w n := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, moveMask_spec, moveMask_spec, moveMask_spec]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, h | h, e⟩
    · exact Or.inl ⟨i,hi,h,e⟩
    · exact Or.inr ⟨i,hi,h,e⟩
  · rintro (⟨i,hi,h,e⟩ | ⟨i,hi,h,e⟩)
    · exact ⟨i,hi,Or.inl h,e⟩
    · exact ⟨i,hi,Or.inr h,e⟩

private theorem moveMask_fixed_pow (w a : Nat) (ha : a < 12) (h : pos w a = a) :
    moveMask w (2 ^ a) = 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [moveMask_spec]
  simp only [List.mem_range,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,rfl,g⟩
    exact h.symm.trans g
  · intro e
    exact ⟨a,ha,rfl,h.trans e⟩

private theorem moveMask_attach (w m : Nat) (a : Fin 6)
    (hf : ∀ i < 5, pos w i = i) :
    moveMask w (attachFrame m a) = attachFrame (moveMask w m) a := by
  unfold attachFrame
  by_cases ha : a.val < 5
  · rw [if_pos ha,if_pos ha,moveMask_or,moveMask_fixed_pow w _ (by omega) (hf _ ha)]
  · simp [ha]

private def certifyAuto (i : Nat) (p : Nat × Nat × List Nat) : Bool :=
  let (w,v,idx) := p
  let move := (outerLines i).map (moveMask w)
  checkPerm w &&
  (outerLines i).all move.contains && move.all (outerLines i).contains &&
  (List.range 5).all (fun a => pos w a == a) &&
  (outerLines i).all (fun m => moveMask v (moveMask w m) == m) &&
  (idx.map (fun j => (outerLines i)[j]?.getD 0) == (outerLines i).map (moveMask v)) &&
  idx.all (· < (outerLines i).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem certifyAutos : (List.range profiles.length).all (fun i =>
    (automorphisms i).all (certifyAuto i)) = true := by decide +kernel

private def assignmentKey (i : Nat) (l : Nat → Fin 6) : Nat :=
  word ((outerLines i).map (fun m => l m == 5))

private theorem auto_relabel {i code : Nat} (hi : i < profiles.length) (hc : code < (automorphisms i).length)
    (l : Nat → Fin 6) :
    ∃ (e : Point ≃ Point) (l' : Nat → Fin 6), respects e ∧
      stateOf12 (innerLines i l') = (stateOf12 (innerLines i l)).image (map e.toEmbedding) ∧
      assignmentKey i l' = relabelKey i code (assignmentKey i l) := by
  generalize hp : (automorphisms i)[code] = p
  obtain ⟨w,v,idx⟩ := p
  have h := List.all_eq_true.mp (List.all_eq_true.mp certifyAutos i (List.mem_range.mpr hi)) _ (List.getElem_mem hc)
  rw [hp] at h
  simp only [certifyAuto,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.contains_iff_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hperm,hcover⟩,hmoves⟩,hfixed⟩,hshape⟩,hidx⟩,hidxb⟩ := h
  obtain ⟨e,he,hepos⟩ := perm_of_check hperm
  let l' (m : Nat) := l (moveMask v m)
  refine ⟨e,l',he,?_,?_⟩
  · rw [← state_map w e hepos]
    have hmap :
        (innerLines i l).map (moveMask w) =
          ((outerLines i).map (moveMask w)).map (fun m => attachFrame m (l' m)) := by
      simp only [innerLines, List.map_map, Function.comp_apply]
      apply List.map_congr_left
      intro m hm
      have h1 := hshape m hm
      have h2 := moveMask_attach w m (l m) (fun a ha => hfixed a (List.mem_range.mpr ha))
      simpa only [l',h1,Function.comp_apply] using h2
    have hset : ((outerLines i).map (moveMask w)).toFinset = (outerLines i).toFinset := by
      ext m
      simp only [List.mem_toFinset]
      exact ⟨hmoves m,hcover m⟩
    rw [hmap]
    have hmem (m : Nat) : m ∈ List.map (moveMask w) (outerLines i) ↔ m ∈ (outerLines i) :=
      ⟨hmoves m,hcover m⟩
    change stateOf12 ((outerLines i).map (fun m => attachFrame m (l' m))) = _
    ext A
    simp only [stateOf12,mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp ((hmem m).mpr hm)
      exact ⟨_,⟨m,⟨q,hq,heq⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨m,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨moveMask w q,hmoves _ (List.mem_map.mpr ⟨q,hq,rfl⟩),rfl⟩,rfl⟩
  · unfold assignmentKey relabelKey
    rw [List.getElem?_eq_getElem hc, Option.getD_some, hp]
    congr 1
    have eq :
        ((outerLines i).map (moveMask v)).map (fun m => l m == 5) =
          idx.map (fun j => (word ((outerLines i).map (fun m => l m == 5))).testBit j) := by
      rw [← hidx, List.map_map]
      apply List.map_congr_left
      intro j hj
      have hj' := hidxb j hj
      simp only [word_testBit,List.getElem?_eq_getElem hj',
        List.getElem?_eq_getElem (by simpa using hj' : j < ((outerLines i).map (fun m => l m == 5)).length),
        List.getElem_map,Option.getD_some,Function.comp_apply]
    calc
      _ = ((outerLines i).map (moveMask v)).map (fun m => l m == 5) := by
        rw [List.map_map] <;> rfl
      _ = _ := eq

private theorem minimal_key (h : OrbitValid) {i : Nat} (hi : i < profiles.length) (h0 : 0 < i)
    (l : Nat → Fin 6) :
    ∃ (e : Point ≃ Point) (l' : Nat → Fin 6), respects e ∧
      stateOf12 (innerLines i l') = (stateOf12 (innerLines i l)).image (map e.toEmbedding) ∧
      orbitOk i (assignmentKey i l') = true := by
  let S := stateOf12 (innerLines i l)
  let P (n : Nat) := ∃ (e : Point ≃ Point) (a : Nat → Fin 6), respects e ∧
    stateOf12 (innerLines i a) = S.image (map e.toEmbedding) ∧ assignmentKey i a = n
  have hP : ∃ n, P n := by
    refine ⟨assignmentKey i l,Equiv.refl _,l,fun _ => rfl,?_,rfl⟩
    have hid : (map (Equiv.refl Point).toEmbedding : Block → Block) = id := funext fun _ => map_refl
    change S = S.image (map (Equiv.refl Point).toEmbedding)
    rw [hid,image_id]
  obtain ⟨e,a,he,ha,hkey⟩ := Nat.find_spec hP
  refine ⟨e,a,he,ha,?_⟩
  have hk : assignmentKey i a < 2 ^ (outerLines i).length := by
    simpa only [assignmentKey,List.length_map] using word_lt ((outerLines i).map (fun m => a m == 5))
  have htest := h i hi h0 _ hk
  by_cases hgood : orbitOk i (assignmentKey i a) = true
  · exact hgood
  simp only [verifyOrbit,if_neg hgood,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨hcode,hless⟩ := htest
  obtain ⟨f,b,hf,hb,hbkey⟩ := auto_relabel hi hcode a
  have hn : P (assignmentKey i b) := by
    refine ⟨e.trans f,b,fun x => (hf (e x)).trans (he x),?_,rfl⟩
    rw [hb,ha,image_image]
    simp only [Function.comp_def,map_twice]
  have hmin := Nat.find_min' hP hn
  omega

private def acceptLabels (i : Nat) (bs : List Nat) : Bool :=
  orbitOk i (word (bs.map (fun b => b &&& 31 == 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem attachBits : (List.range profiles.length).all (fun i =>
    (outerLines i).all (fun m =>
      (List.finRange 6).all (fun a => ((attachFrame m a &&& 31) == 0) == (a == 5)))) = true := by
  decide +kernel

private lemma accept_normalized {i : Nat} (hi : i < profiles.length) (l : Nat → Fin 6)
    (f : Equiv.Perm (Fin 6)) (hf : f 5 = 5)
    (hk : orbitOk i (assignmentKey i l) = true) :
    acceptLabels i (List.zipWith attachFrame (outerLines i) (((outerLines i).map l).map f)) = true := by
  have hattach := List.all_eq_true.mp attachBits i (List.mem_range.mpr hi)
  simp only [List.map_map]
  have haux (ms : List Nat) (hms : ∀ m ∈ ms, m ∈ outerLines i) :
      (List.zipWith attachFrame ms (ms.map (f ∘ l))).map (fun b => b &&& 31 == 0) =
        ms.map (fun m => l m == 5) := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,Function.comp_apply]
      have h1 : ((attachFrame m (f (l m)) &&& 31) == 0) = (f (l m) == 5) :=
        beq_iff_eq.mp (List.all_eq_true.mp
          (List.all_eq_true.mp hattach _ (hms _ List.mem_cons_self)) _ (by simp))
      have h2 : (f (l m) == 5) = (l m == 5) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun e => f.injective (e.trans hf.symm),fun e => (congrArg f e).trans hf⟩
      rw [h1,h2,ih (fun m hm => hms m (List.mem_cons_of_mem _ hm))]
  simpa only [acceptLabels,haux _ (fun _ h => h),assignmentKey] using hk

private def acceptPrefix (i : Nat) (bs : List Nat) : Bool :=
  prefixOk i bs.length (word (bs.map (fun b => b &&& 31 == 0)))

private lemma word_append (xs ys : List Bool) :
    word (xs ++ ys) = word xs + 2 ^ xs.length * word ys := by
  induction xs with
  | nil => simp [word]
  | cons x xs ih =>
    cases x <;> simp [word,Nat.bit,ih,pow_succ] <;> ring

private lemma acceptPrefix_sound (hv : OrbitValid) {i : Nat}
    (hi : i < profiles.length) (h0 : 0 < i) {bs : List Nat}
    (hl : bs.length = (outerLines i).length)
    (ha : acceptLabels i bs = true) (pref rest : List Nat) (he : bs = pref ++ rest) :
    acceptPrefix i pref = true := by
  let bits (xs : List Nat) := xs.map (fun b => b &&& 31 == 0)
  have hw : word (bits bs) < 2 ^ (outerLines i).length := by
    simpa [bits,hl] using word_lt (bits bs)
  have hk : orbitOk i (word (bits bs)) = true := ha
  have hv' := hv i hi h0 _ hw
  simp only [verifyOrbit,if_pos hk] at hv'
  have hp : pref.length < (outerLines i).length + 1 := by
    have e := congrArg List.length he
    rw [List.length_append,hl] at e
    omega
  have hv'' := List.all_eq_true.mp hv' _ (List.mem_range.mpr hp)
  change prefixOk i pref.length (word (bits pref)) = true
  have hword : word (bits bs) % 2 ^ pref.length = word (bits pref) := by
    rw [he,show bits (pref ++ rest) = bits pref ++ bits rest by simp [bits],word_append]
    rw [show (bits pref).length = pref.length by simp [bits], Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by simpa [bits] using word_lt (bits pref))
  rwa [hword] at hv''

private def zipColor : List Nat → Nat → List Nat → Bool
  | [], _, _ => true
  | m :: ms, code, used =>
    let j := code &&& 7
    match used[j]? with
    | none => false
    | some u => m &&& u == 0 &&
      zipColor ms (code >>> 3) (used.set j (m ||| u))

private theorem acc_disjoint (xs : List Nat) (acc : Nat) :
    pairwiseDisjoint xs acc = true ↔
      pairwiseDisjoint xs 0 = true ∧ joined xs &&& acc = 0 := by
  induction xs generalizing acc with
  | nil => simp [pairwiseDisjoint,joined]
  | cons x xs ih =>
    simp only [pairwiseDisjoint,Bool.and_eq_true,beq_iff_eq,Nat.and_zero,true_and,Nat.or_zero]
    rw [ih (x ||| acc), ih x]
    change (x &&& acc = 0 ∧
        pairwiseDisjoint xs 0 = true ∧ joined xs &&& (x ||| acc) = 0) ↔
      (pairwiseDisjoint xs 0 = true ∧ joined xs &&& x = 0) ∧
        (x ||| joined xs) &&& acc = 0
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_right,Nat.or_eq_zero_iff,Nat.or_eq_zero_iff]
    tauto

private def initialClasses : List (List Nat) := (baseMasks.map (fun m => [m])) ++ [[]]

private theorem zipColor_sound (work : List Nat) (code : Nat) (cs : List (List Nat))
    (hg : ∀ c ∈ cs, pairwiseDisjoint c 0 = true)
    (h : zipColor work code (cs.map joined) = true) :
    ∃ cs' : List (List Nat), cs'.length = cs.length ∧
      (∀ c ∈ cs', pairwiseDisjoint c 0 = true) ∧
      (∀ x ∈ cs.flatten ++ work, x ∈ cs'.flatten) := by
  induction work generalizing code cs with
  | nil => exact ⟨cs,rfl,hg,by simp⟩
  | cons m ms ih =>
    let j := code &&& 7
    change (match (cs.map joined)[j]? with
      | none => false
      | some u => m &&& u == 0 &&
        zipColor ms (code >>> 3) ((cs.map joined).set j (m ||| u))) = true at h
    by_cases hj : j < cs.length
    · have hj' : j < (cs.map joined).length := by simpa using hj
      let old := cs[j]
      let nxt := cs.set j (m :: old)
      simp only [List.getElem?_eq_getElem hj',List.getElem_map,Bool.and_eq_true,beq_iff_eq] at h
      have hn (c : List Nat) (hc : c ∈ nxt) : pairwiseDisjoint c 0 = true := by
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hc
        have hk' : k < cs.length := by simpa [nxt] using hk
        by_cases e : j = k
        · subst k
          simp only [nxt,List.getElem_set_self,pairwiseDisjoint,Nat.and_zero,beq_self_eq_true,
            Bool.true_and,Nat.or_zero]
          exact (acc_disjoint old m).mpr ⟨hg old (List.getElem_mem hj),
            by rw [Nat.and_comm]; exact h.1⟩
        · rw [show nxt[k] = cs[k] from List.getElem_set_ne e hk]
          exact hg _ (List.getElem_mem hk')
      have heq : nxt.map joined = (cs.map joined).set j (m ||| joined old) := by
        simp [nxt,List.map_set,joined]
      obtain ⟨out,hl,hh,hmem⟩ := ih (code >>> 3) nxt hn (heq.symm ▸ h.2)
      refine ⟨out,hl.trans List.length_set,hh,?_⟩
      intro x hx
      apply hmem
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ys,hys,hxy⟩ := List.mem_flatten.mp hx
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hys
        have hk' : k < nxt.length := by simpa [nxt] using hk
        apply List.mem_append_left
        refine List.mem_flatten.mpr ⟨nxt[k],List.getElem_mem hk',?_⟩
        by_cases e : j = k
        · subst k
          simpa only [nxt,List.getElem_set_self] using List.mem_cons_of_mem m hxy
        · rwa [show nxt[k] = cs[k] from List.getElem_set_ne e hk']
      · rcases List.mem_cons.mp hx with rfl | hx
        · have hjn : j < nxt.length := by simpa [nxt] using hj
          apply List.mem_append_left
          exact List.mem_flatten.mpr ⟨nxt[j],List.getElem_mem hjn,
            by simp only [nxt,List.getElem_set_self,List.mem_cons_self]⟩
        · exact List.mem_append_right _ hx
    · have hj' : (cs.map joined).length ≤ j := by simpa using Nat.le_of_not_gt hj
      simp [List.getElem?_eq_none hj'] at h

private def certColor (blocks : List Nat) (code : Nat) : Bool :=
  let pairs := selectPairs blocks
  pairs.all crossMasks.contains &&
    pairwiseDisjoint pairs 0 &&
    (joined (crossHits (pairs ++ blocks)) == 4095) &&
    zipColor (pairs ++ blocks) code [31,33,34,36,40,48,0]

private theorem certColor_sound {bs : List Nat} {code : Nat}
    (hb : ∀ b ∈ bs, b < 4096) (h : certColor bs code = true) :
    Result (stateOf12 bs) := by
  simp only [certColor,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hm⟩,hh⟩,hc⟩ := h
  have hi : ∀ c ∈ initialClasses, pairwiseDisjoint c 0 = true := by decide +kernel
  have hj : initialClasses.map joined = [31,33,34,36,40,48,0] := by decide +kernel
  obtain ⟨cs,hlen,hdisj,hcover⟩ := zipColor_sound _ code initialClasses hi (hj.symm ▸ hc)
  have hlo : initialClasses.length = 7 := by decide
  have hf : initialClasses.flatten = baseMasks := by decide
  apply color_result bs (selectPairs bs) cs hb
    (fun p hp' => List.contains_iff_mem.mp (List.all_eq_true.mp hp p hp'))
  simp only [checkWitness,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem]
  refine ⟨⟨⟨⟨hlen.trans hlo,hdisj⟩,?_⟩,hm⟩,hh⟩
  intro x hx
  apply hcover
  rw [hf]
  simp only [List.mem_append] at hx ⊢
  tauto

private def IsCanonical (n : Nat) : List (Fin 6) → Prop
  | [] => True
  | a :: as =>
      (a = 5 ∨ a.val ≤ n) ∧ IsCanonical (if a = 5 then n else max n (a.val + 1)) as

/-- Point labels appear in order of their first use. The unattached label
is kept fixed. -/
private theorem canonicalize (labels : List (Fin 6)) (n : Nat) (hn : n ≤ 5) :
    ∃ f : Equiv.Perm (Fin 6), f 5 = 5 ∧
      (∀ a, a.val < n → f a = a) ∧ IsCanonical n (labels.map f) := by
  classical
  cases labels with
  | nil => exact ⟨Equiv.refl _,rfl,fun _ _ => rfl,trivial⟩
  | cons a as =>
    by_cases ha : a = 5
    · subst a
      obtain ⟨f,hf,hfix,hcan⟩ := canonicalize as n hn
      exact ⟨f,hf,hfix,by simpa [IsCanonical,hf] using hcan⟩
    have ha5 : a.val < 5 := by
      have hlt := a.isLt
      have hne : a.val ≠ 5 := fun h => ha (Fin.ext h)
      omega
    by_cases hal : a.val ≤ n
    · obtain ⟨f,hf,hfix,hcan⟩ := canonicalize as (max n (a.val+1)) (by omega)
      have hfa : f a = a := hfix a (by omega)
      exact ⟨f,hf,fun b hb => hfix b (by omega),by
        simpa [IsCanonical,hfa,ha,hal] using hcan⟩
    · let b : Fin 6 := ⟨n, by omega⟩
      let p := Equiv.swap a b
      have hb : b ≠ 5 := fun eq => by
        have e := congrArg Fin.val eq
        change n = 5 at e
        omega
      have hp : p 5 = 5 := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
      have hpa : p a = b := Equiv.swap_apply_left a b
      have hfixp (c : Fin 6) (hc : c.val < n) : p c = c :=
        Equiv.swap_apply_of_ne_of_ne
          (fun e => by have := congrArg Fin.val e; omega)
          (fun e => by have h := congrArg Fin.val e; change c.val = n at h; omega)
      obtain ⟨f,hf,hfix,hcan⟩ := canonicalize (as.map p) (n+1) (by omega)
      have hfb : f b = b := hfix b (by change n < n + 1; omega)
      refine ⟨p.trans f, by simpa [Equiv.trans_apply,hp] using hf,
        fun c hc => by simpa [Equiv.trans_apply,hfixp c hc] using hfix c (by omega),?_⟩
      have hval : b.val = n := rfl
      simpa [List.map_map,Function.comp_def,IsCanonical,Equiv.trans_apply,hpa,hfb,hb,hval] using hcan
termination_by labels.length
decreasing_by all_goals simp_wf

private def framePerm (f : Equiv.Perm (Fin 6)) : Equiv.Perm Point where
  toFun x := if h : x.val < 6 then (f ⟨x.val,h⟩).castLE (by decide) else x
  invFun x := if h : x.val < 6 then (f.symm ⟨x.val,h⟩).castLE (by decide) else x
  left_inv x := by
    by_cases h : x.val < 6
    · simp [h, (f ⟨x.val,h⟩).isLt]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < 6
    · simp [h, (f.symm ⟨x.val,h⟩).isLt]
    · simp [h]

private lemma framePerm_respects (f : Equiv.Perm (Fin 6)) (hf : f 5 = 5) :
    respects (framePerm f) := by
  intro x
  by_cases hx : x.val < 6
  · let a : Fin 6 := ⟨x.val,hx⟩
    have hEq : (f a).val = 5 ↔ a.val = 5 := by
      constructor
      · intro h
        exact congrArg Fin.val (f.injective ((Fin.ext h : f a = 5).trans hf.symm))
      · intro h
        exact congrArg Fin.val ((congrArg f (Fin.ext h : a = 5)).trans hf)
    have hlt : (f a).val < 5 ↔ a.val < 5 := by
      have ha := a.isLt
      have hb := (f a).isLt
      omega
    change stance (framePerm f x).val = stance x.val
    have hval : (framePerm f x).val = (f a).val := by simp [framePerm,hx,a]
    rw [hval]
    change stance (f a).val = stance a.val
    simp [stance, hEq, hlt]
  · have he : framePerm f x = x := by simp [framePerm,hx]
    rw [he]

private lemma decode_attach (m : Nat) (a : Fin 6) :
    decode12 (attachFrame m a) =
      if a = 5 then decode12 m else insert (a.castLE (by decide)) (decode12 m) := by
  have ha : a.val < 5 ↔ a ≠ 5 := by
    have := a.isLt
    constructor
    · intro hl e
      have h := congrArg Fin.val e
      change a.val = 5 at h
      omega
    · intro hn
      have he : a.val ≠ 5 := fun h => hn (Fin.ext h)
      omega
  by_cases he : a = 5
  · simp [attachFrame,ha,he]
  · simp only [attachFrame,if_pos (ha.mpr he),if_neg he]
    ext x
    simp only [decode12,mem_filter,mem_univ,true_and,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,mem_insert]
    simp only [Fin.ext_iff,Fin.val_castLE]
    tauto

private lemma framePerm_attach (f : Equiv.Perm (Fin 6)) (hf : f 5 = 5)
    (m : Nat) (hm : decode12 m ⊆ outer) (a : Fin 6) :
    (decode12 (attachFrame m a)).map (framePerm f).toEmbedding =
      decode12 (attachFrame m (f a)) := by
  have hout : (decode12 m).map (framePerm f).toEmbedding = decode12 m := by
    have hfix (x : Point) (hx : x ∈ decode12 m) : framePerm f x = x := by
      have h := (mem_filter.mp (hm hx)).2
      simp [framePerm,show ¬ x.val < 6 by omega]
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      change framePerm f y ∈ decode12 m
      rwa [hfix y hy]
    · intro hx
      exact mem_map.mpr ⟨x,hx,hfix x hx⟩
  have hfa : f a = 5 ↔ a = 5 := ⟨fun h => f.injective (h.trans hf.symm),
    fun h => (congrArg f h).trans hf⟩
  simp only [decode_attach, hfa]
  by_cases ha : a = 5
  · simpa [ha] using hout
  · simp only [ha,if_false,map_insert,hout]
    have he : framePerm f (a.castLE (by decide)) = (f a).castLE (by decide) := by
      simp [framePerm,a.isLt]
    exact congrArg (fun x : Point => insert x (decode12 m)) he

private def dataOk (blocks : List Nat) : Bool :=
  let big := blocks.filter (fun m => 3 ≤ count12 m)
  4 ≤ big.length && (joined big &&& 4032 == 4032) &&
    ((blocks.dedup.map (fun m => (count12 m).choose 2 - 1)).sum ≤ 21)

private def choiceLabels (n : Nat) : List (Fin 6) :=
  5 :: ((List.finRange 6).filter (fun a => a.val < 5 && a.val ≤ n))


private def enumerate (i : Nat) : List Nat → List Nat → Nat → List (List Nat)
  | [], done, _ => if acceptLabels i done && dataOk done then [done] else []
  | m :: ms, done, n =>
    if acceptPrefix i done then
      (choiceLabels n).flatMap fun a =>
        let b := attachFrame m a
        if count12 b ≤ 5 &&
          done.all (fun x => x == b || clearBit (x &&& b) == 0) then
          enumerate i ms (done ++ [b]) (if a = 5 then n else max n (a.val + 1))
        else []
    else []


private theorem dataOk_sound {blocks : List Nat} (h : Valid blocks) : dataOk blocks = true := by
  let big := blocks.filter (fun m => 3 ≤ count12 m)
  have hbig : big.toFinset = blocks.toFinset.filter (fun m => 3 ≤ count12 m) := by
    ext m
    simp [big]
  obtain ⟨_,_,hnum,hcov,hcost⟩ := h
  have hlen : 4 ≤ big.length := by
    rw [← hbig] at hnum
    exact hnum.trans (List.toFinset_card_le big)
  have hcov' : joined big &&& 4032 = 4032 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : Nat.testBit 4032 j = true
    · have hj12 : j < 12 := by
        by_contra h
        have hz := Nat.testBit_lt_two_pow
          ((by decide : 4032 < 2 ^ 12).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ j)))
        simp_all
      have hj6 : 6 ≤ j := by
        by_contra! hz
        interval_cases j <;> contradiction
      obtain ⟨m, hm, hb⟩ := hcov j (List.mem_toFinset.mpr
        (List.mem_range'_1.mpr ⟨hj6,by omega⟩))
      rw [← hbig] at hm
      rw [hj, (bit_joined _ _).mpr ⟨m,List.mem_toFinset.mp hm,hb⟩]
      rfl
    · simp [Bool.eq_false_iff.mpr hj]
  have hc' : (blocks.dedup.map (fun m => (count12 m).choose 2 - 1)).sum ≤ 21 := by
    rw [← List.sum_toFinset _ (List.nodup_dedup _)]
    have he : blocks.dedup.toFinset = blocks.toFinset := by ext; simp
    rwa [he]
  simp [dataOk,big,hlen,hcov',hc']

private def nextOk (b : Nat) (done : List Nat) : Bool :=
  count12 b ≤ 5 && done.all (fun x => x == b || clearBit (x &&& b) == 0)

private theorem nextOk_valid {b : Nat} {done tail : List Nat}
    (h : Valid (done ++ b :: tail)) : nextOk b done = true := by
  have hb : b ∈ (done ++ b :: tail).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_right _ List.mem_cons_self)
  simp only [nextOk,Bool.and_eq_true]
  refine ⟨decide_eq_true (h.1 _ hb),List.all_eq_true.mpr ?_⟩
  intro x hx
  by_cases e : x = b
  · simp [e]
  · simp only [Bool.or_eq_true]
    exact Or.inr ((clearBit_zero_iff _).mpr
      (h.2.1 x (List.mem_toFinset.mpr (List.mem_append_left _ hx)) b hb e))

private theorem enumerate_sound (i : Nat) (todo done : List Nat) (n : Nat) (labels : List (Fin 6))
    (hlen : todo.length = labels.length) (hcan : IsCanonical n labels)
    (hb : ∀ m ∈ done ++ List.zipWith attachFrame todo labels, m < 4096)
    (hv : Valid (done ++ List.zipWith attachFrame todo labels))
    (haok : acceptLabels i (done ++ List.zipWith attachFrame todo labels) = true)
    (hguard : ∀ pref rest, done ++ List.zipWith attachFrame todo labels = pref ++ rest →
      acceptPrefix i pref = true)
    : done ++ List.zipWith attachFrame todo labels ∈ enumerate i todo done n := by
  induction todo generalizing done n labels with
  | nil =>
    simp only [List.zipWith_nil_left, List.append_nil] at hb hv haok ⊢
    simp [enumerate,haok,dataOk_sound hv]
  | cons m ms ih =>
    cases labels with
    | nil => simp at hlen
    | cons a as =>
      have ha : a ∈ choiceLabels n := by
        rcases hcan.1 with h | h
        · simp [choiceLabels,h]
        · by_cases e : a = 5
          · simp [choiceLabels,e]
          · have ha := a.isLt
            have ha' : a.val ≠ 5 := fun h => e (Fin.ext h)
            have hlt : a.val < 5 := by omega
            simp [choiceLabels,hlt,h]
      have hnext := nextOk_valid hv
      have hd := hguard done _ rfl
      simp only [enumerate, if_pos hd]
      refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
      change (_ : List Nat) ∈
        (if nextOk (attachFrame m a) done then
          enumerate i ms (done ++ [attachFrame m a]) (if a = 5 then n else max n (a.val+1))
        else [])
      simp only [hnext,if_true]
      simpa only [List.zipWith_cons_cons,List.append_assoc,List.singleton_append] using
        ih (done ++ [attachFrame m a]) _ as (by simpa using hlen) hcan.2
          (by simpa only [List.zipWith_cons_cons,List.append_assoc,List.singleton_append] using hb)
          (by simpa only [List.zipWith_cons_cons,List.append_assoc,List.singleton_append] using hv)
          (by simpa only [List.zipWith_cons_cons,List.append_assoc,List.singleton_append] using haok)
          (fun pref rest he => hguard pref rest (by
            simpa only [List.zipWith_cons_cons,List.append_assoc,List.singleton_append] using he))

private theorem state_transport (f : Equiv.Perm (Fin 6)) (hf : f 5 = 5)
    (ms : List Nat) (as : List (Fin 6)) (h : ∀ m ∈ ms, decode12 m ⊆ outer) :
    stateOf12 (List.zipWith attachFrame ms (as.map f)) =
      (stateOf12 (List.zipWith attachFrame ms as)).image (map (framePerm f).toEmbedding) := by
  induction ms generalizing as with
  | nil => simp [stateOf12]
  | cons m ms ih =>
    cases as with
    | nil => simp [stateOf12]
    | cons a as =>
      simp only [List.map_cons,List.zipWith_cons_cons,state_cons,image_insert]
      rw [framePerm_attach f hf m (h m List.mem_cons_self) a]
      rw [ih as (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem attach_bound {ms : List Nat} (hm : ∀ m ∈ ms, m < 4096)
    (as : List (Fin 6)) : ∀ x ∈ List.zipWith attachFrame ms as, x < 4096 := by
  induction ms generalizing as with
  | nil => simp
  | cons m ms ih =>
    cases as with
    | nil => simp
    | cons a as =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · unfold attachFrame
        split
        · exact Nat.or_lt_two_pow (n := 12) (hm _ List.mem_cons_self)
            (Nat.pow_lt_pow_right (by decide) (by have := a.isLt; omega))
        · exact hm _ List.mem_cons_self
      · exact ih (fun j hj => hm j (List.mem_cons_of_mem _ hj)) _ _ hx

private theorem affected_valid {e : Point ≃ Point} (he : respects e)
    (xs ys : List Nat) (hh : stateOf12 ys = (stateOf12 xs).image (map e.toEmbedding))
    (h : SpaceValid xs) : SpaceValid ys := by
  obtain ⟨hs,hl,hn,hcov,hcost⟩ := h
  unfold SpaceValid at *
  dsimp only
  rw [hh]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [card_map]
    exact hs _ hB
  · intro A hA B hB hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    rw [← map_inter,card_map]
    exact hl _ hU _ hV (fun eq => hne (congrArg _ eq))
  · have hfil : ((stateOf12 xs).image (map e.toEmbedding)).filter (fun a => 3 ≤ a.card) =
        ((stateOf12 xs).filter (fun a => 3 ≤ a.card)).image (map e.toEmbedding) := by
      ext a
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨b,hb,rfl⟩,hc⟩
        exact ⟨b,⟨hb,card_map _ ▸ hc⟩,rfl⟩
      · rintro ⟨b,⟨hb,hc⟩,rfl⟩
        exact ⟨⟨b,hb,rfl⟩,by simpa using hc⟩
    rwa [hfil,card_image_of_injective _ (map_injective _)]
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨a,ha,hc,hy⟩ := hcov y ((respects_outer he y).mp hx)
    exact ⟨a.map e.toEmbedding,mem_image_of_mem _ ha,by simpa using hc,
      mem_map_equiv.mpr hy⟩
  · rw [sum_image (fun _ _ _ _ h => map_injective _ h)]
    simpa using hcost

private theorem outerLines_shape {i : Nat} (hi : i < profiles.length) :
    ∀ m ∈ outerLines i, m < 4096 ∧ decode12 m ⊆ outer := by
  have h : (List.range profiles.length).all (fun j =>
      (outerLines j).all (fun m => decide (m < 4096 ∧ decode12 m ⊆ outer))) = true := by
    decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi)) m hm)

private theorem search_sound (hvOrbit : OrbitValid) {i : Nat} (hi : i < profiles.length) (h0 : 0 < i) (label : Nat → Fin 6)
    (hv : SpaceValid (innerLines i label))
    (hk : orbitOk i (assignmentKey i label) = true)
    (hn : ∀ bs ∈ enumerate i (outerLines i) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs)) :
    Result (stateOf12 (innerLines i label)) := by
  let ms := outerLines i
  let src := ms.map label
  obtain ⟨f,hf,_,hcan⟩ := canonicalize src 0 (by decide)
  have he := framePerm_respects f hf
  apply pullback he
  let dst := src.map f
  have hzip : List.zipWith attachFrame ms src = innerLines i label := by
    change List.zipWith attachFrame ms (ms.map label) = ms.map (fun m => attachFrame m (label m))
    induction ms with
    | nil => rfl
    | cons m rest ih => simp [ih]
  have hshape := outerLines_shape hi
  have htransport := state_transport f hf ms src (fun m hm => (hshape m hm).2)
  rw [hzip] at htransport
  rw [← htransport]
  have hbound := attach_bound (fun m hm => (hshape m hm).1) dst
  have hak := accept_normalized hi label f hf hk
  have hlen : (List.zipWith attachFrame ms dst).length = ms.length := by
    simp [List.length_zipWith,dst,src]
  apply hn _ _ hbound
  exact enumerate_sound i ms [] 0 dst (by simp [dst,src]) hcan hbound
    (valid_masks hbound (affected_valid he _ _ htransport hv)) hak
    (acceptPrefix_sound hvOrbit hi h0 hlen hak)

private abbrev Node := List Nat × List Nat × Nat

private def nodeRows (i : Nat) (node : Node) : List (List Nat) :=
  enumerate i node.1 node.2.1 node.2.2

private def frontier : Nat → List Nat → List Nat → Nat → List Node
  | 0, todo, done, n => [(todo,done,n)]
  | _+1, [], done, n => [([],done,n)]
  | fuel+1, m :: ms, done, n =>
    (choiceLabels n).flatMap fun a =>
      let b := attachFrame m a
      if nextOk b done then
        frontier fuel ms (done ++ [b]) (if a = 5 then n else max n (a.val+1))
      else []

private theorem frontier_complete (i fuel : Nat) (todo done : List Nat) (n : Nat)
    (bs : List Nat) (hb : bs ∈ enumerate i todo done n) :
    ∃ node ∈ frontier fuel todo done n, bs ∈ nodeRows i node := by
  induction fuel generalizing todo done n with
  | zero => exact ⟨(todo,done,n),by simp [frontier],hb⟩
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨([],done,n),by simp [frontier],hb⟩
    | cons m ms =>
      by_cases hg : acceptPrefix i done = true
      · simp only [enumerate,if_pos hg] at hb
        obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hb
        by_cases hh : nextOk (attachFrame m a) done = true
        · change bs ∈ (if nextOk (attachFrame m a) done then _ else []) at hb
          rw [if_pos hh] at hb
          obtain ⟨node,hn,hbs⟩ := ih ms _ _ hb
          exact ⟨node,List.mem_flatMap.mpr ⟨a,ha,by simpa only [if_pos hh] using hn⟩,hbs⟩
        · change bs ∈ (if nextOk (attachFrame m a) done then _ else []) at hb
          rw [if_neg hh] at hb
          exact (List.not_mem_nil hb).elim
      · simp only [enumerate,if_neg hg] at hb
        exact (List.not_mem_nil hb).elim

private def roots (i : Nat) : List Node :=
  frontier 6 (outerLines i) [] 0

private def checkRows : List (List Nat) → List Nat → Bool
  | [], [] => true
  | bs :: rest, cert :: certs => certColor bs cert && checkRows rest certs
  | _, _ => false

private theorem checkRows_sound (rows : List (List Nat)) (codes : List Nat)
    (h : checkRows rows codes = true) :
    ∀ bs ∈ rows, (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  induction rows generalizing codes with
  | nil => simp
  | cons row rest ih =>
    cases codes with
    | nil => simp [checkRows] at h
    | cons c cs =>
      simp only [checkRows,Bool.and_eq_true] at h
      intro bs hb hsize
      rcases List.mem_cons.mp hb with rfl | hb
      · exact certColor_sound hsize h.1
      · exact ih cs h.2 _ hb hsize

private def checkChunk (i start len : Nat) (codes : List Nat) : Bool :=
  checkRows ((((roots i).drop start).take len).flatMap (nodeRows i)) codes

private theorem chunk_mem {i start len j : Nat}
    (hj : j < (roots i).length) (hs : start ≤ j) (he : j < start + len) :
    (roots i)[j] ∈ ((roots i).drop start).take len := by
  have h : j - start < (((roots i).drop start).take len).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have eq : (((roots i).drop start).take len)[j - start] = (roots i)[j] := by
    simp only [List.getElem_take,List.getElem_drop]
    congr 1
    omega
  exact eq ▸ List.getElem_mem h

private def RangeOK (i start len : Nat) : Prop :=
  ∀ j (hj : j < (roots i).length), start ≤ j → j < start+len →
    ∀ bs ∈ nodeRows i (roots i)[j], (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs)

private theorem range_join {i start left right : Nat}
    (hl : RangeOK i start left) (hr : RangeOK i (start+left) right) : RangeOK i start (left+right) := by
  intro j hj hs he
  by_cases hx : j < start+left
  · exact hl j hj hs hx
  · exact hr j hj (by omega) (by omega)

private theorem range_checked {i start len : Nat} {codes : List Nat}
    (h : checkChunk i start len codes = true) : RangeOK i start len := by
  intro j hj hs he bs hb hsize
  exact checkRows_sound _ _ h bs (List.mem_flatMap.mpr ⟨_,chunk_mem hj hs he,hb⟩) hsize

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_0 : checkChunk 1 0 2
  [0x853330758409, 0x46b328718409, 0x853330758409, 0x1516218e3081, 0x17b2aac8d0049, 0x46d7206e0409, 0x8897286e8409, 0x1562e42dc081, 0xaa17606f0409, 0x1542ec2de081, 0x1512e4cdc081, 0x1918eb82a650,
   0x4c5d49ca98049, 0x5498d8918409, 0x43b34aca98049, 0x5362d8b58409, 0x46d2d8918409, 0x8e05bb23081, 0xc542d8958409, 0x46c2d8958409, 0xb585b86b081, 0x5742d8998409, 0xae85b873081, 0x8e85bb2b081,
   0xce51d125450, 0xd542c38e0409, 0xea859b34081, 0x14a85bd33081, 0xe951e125450, 0x1aa85971c081, 0xe951e125450, 0x16151bc33450, 0x15621b863081, 0x16221b873081, 0x153223c74081, 0x252c4546688,
   0x15631b323081, 0x15332b326081, 0x3331d545888, 0xae85b873081, 0x31b1841b888, 0x1aa843a44681, 0x3191841ba88, 0x1aa843a44681, 0x3331d545888, 0x3531e543888, 0x589b18b18409, 0xc55318b18409,
   0xb5a63863081, 0xb5a63863081, 0x19d63424a88, 0x1aa2e3865081, 0x1e363584a88, 0x1e363584a88, 0xaa4c58b98409, 0x7280bb2b081, 0x395858918409, 0xcad858918409, 0x72b0bb23081, 0x195b0b323081,
   0x19d63424a88, 0x1aa94b304681, 0x1e363584a88, 0x343634c3a88, 0x32b0b323081, 0x195b0b323081, 0xeb53504688, 0x195b0b323081, 0x19d53546888, 0x21d53546688, 0x195b0b323081, 0x19953584a88,
   0x31953544688, 0x193b0b325081, 0x1c353546888, 0x343534c3888, 0x343534c3888, 0x46c2c38e0409, 0x15181971c081, 0x889cc38e8409, 0x15621c65c081, 0xaa1d73103409, 0x15421c65e081, 0x15121e71c081,
   0x222c4a86ac8, 0x8b52c38e8409, 0x4f4343960409, 0x8d05d71c081, 0x4f4343960409, 0x8d85d71c081, 0x15685e65c081, 0x9e86e66c081, 0x21c9ca83a88, 0x589b03ae0409, 0x4f6303b60409, 0x8e06475c081,
   0x9da64674081, 0x19ca3a84a88, 0x1d666d4ad0049, 0x354a438e0409, 0xb94c438e0409, 0x7280d71c081, 0xab3873103409, 0x5610d71d081, 0xab3873103409, 0x5610d71d081, 0x156109720681, 0x19c23a84a88,
   0xcad843903409, 0x56b0e71d081, 0x195b09720681, 0x19d63c84a88, 0x156709720681, 0xcaa3685688, 0x156709720681, 0x19ca3a84a88, 0x29ca3684688, 0x191b1971d081, 0x32366684ac8, 0x191b1971d081,
   0x31aa3684688, 0x191b1971d081, 0x352a3684688, 0x342a3685688, 0x15685971c081, 0x31b63684688, 0x15485975e081, 0x32366684ac8, 0x32366684ac8, 0xcaa3685688, 0x31aa3684688, 0x342a3685688,
   0x352a3684688, 0x342a3685688, 0x352a3684688, 0x55323ae0409, 0xa9d6179c081, 0x31aa3684688, 0x352a3684688, 0x3266176c081, 0xeaa3684688, 0x31aa3684688, 0x352a3684688, 0x352a3684688,
   0x195863ae8409, 0xb585971c081, 0x15685971c081, 0x21dac685688, 0x223ac685cc8, 0x32a5971c081, 0xdcac684688, 0xdcac684688, 0x21cac685688, 0x252ac686688, 0x262ac685688, 0xb6a63ae0409,
   0x4f6a63b60409, 0xa6b0975d081, 0x195b09720681, 0x311626a2ac8, 0x34362682ac8, 0x2a709725081, 0xae709725081, 0xcd62682ac8, 0x156709720681, 0xcd62682ac8, 0x311626a2ac8, 0x162709770681,
   0x34362682ac8, 0x34362682ac8, 0x34362682ac8, 0x2a94971c081, 0xae94971c081, 0xeb1a6828c8, 0x194949768681, 0x31b1a6828c8, 0x29d1a6828c8, 0x194949768681, 0x3531a6828c8, 0x2e31a6828c8,
   0x3531a6828c8, 0x531a6828c8, 0xeb1a6828c8, 0xdd1a6828c8, 0x29d1a6828c8, 0x3531a6828c8, 0x3531a6828c8, 0x3531a6828c8, 0x3531a6828c8] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_2 : checkChunk 1 2 2
  [0x1d5e95a898049, 0x439d99aa98049, 0x589b28718409, 0x473968718409, 0xc63ae2a98049, 0x589968718409, 0xd632d2e5081, 0xd53352e6081, 0x13318a16b08, 0x43938eaa98049, 0x533370758409, 0x46b328718409,
   0x8d0658e3081, 0xc63ae2a98049, 0x464370758409, 0x564385798409, 0x8e86e8eb081, 0xea871af4081, 0x13318a16b08, 0x464370758409, 0x464370758409, 0x8e86e8eb081, 0x564385798409, 0xac871af3081,
   0x8e86e8eb081, 0x21a986154c8, 0xd543856e0409, 0xea871af4081, 0x14a86e8de081, 0x23298c15508, 0x1aa871adc081, 0x342986154c8, 0x23298c15508, 0x33957a2aa0049, 0x1d5471a6a0049, 0x393868718409,
   0x1d6675a6a0049, 0x2a4a70758409, 0x5acc44758409, 0x6b4a70760409, 0x5580e8eb081, 0x6b5870728409, 0x56b0eae3081, 0x6b5870728409, 0x56b0eae3081, 0xb570d2e3081, 0x15670e2e3081, 0x8b53612708,
   0xc89960758409, 0xb5b09ce3081, 0x21a986154c8, 0x252986164c8, 0x252986164c8, 0x36ccf2898049, 0x46d320798409, 0x1518e9cdc081, 0x16360614ac8, 0x46d320798409, 0x46d320798409, 0xae8c9adc081,
   0x1518e9cdc081, 0x31aa06144c8, 0x1518e9cdc081, 0x352a06144c8, 0x2c2a06164c8, 0x46d320798409, 0xb4869aeb081, 0xd6869aec081, 0x31b106128c8, 0xd4869cf5081, 0x353106128c8, 0x353106128c8,
   0x2a6618e3081, 0xb56618e3081, 0xcb506128c8, 0x116661aeb081, 0x21d50612ac8, 0x21d50612ac8, 0x154669ce3081, 0x343506128c8, 0x343506128c8, 0x1626698f3081, 0x343506128c8, 0x343506128c8,
   0x343506128c8, 0x2ad860798409, 0x5ad6606e0409, 0xb1a218e3081, 0xa9d618e3081, 0xb5a618e3081, 0xb56618e3081, 0x8b546128c8, 0x5ad6606e0409, 0xb58098eb081, 0xb56098e3081, 0xb56098e3081,
   0x8a9c6144c8, 0xae709ae3081, 0x8a9c6144c8, 0x5ad6606e0409, 0xae8c9adc081, 0xa6ac9adc081, 0xa6ac9adc081, 0x8cac6144c8, 0xae8c9adc081, 0x8b546128c8, 0x20394612ac8, 0x8b946128c8,
   0x474344758409, 0x8c82e2eb081, 0xa89d04718409, 0x8d6252e3081, 0x549b04718409, 0xa622e2eb081, 0x1152262eb081, 0x21ca80d54c8, 0x8e72d2e3081, 0xa632e2eb081, 0x31aa00d44c8, 0xa6b0e2dd081,
   0x8db362e3081, 0x21cd00d2ac8, 0xab3304718409, 0x8e72d2e3081, 0x8e72d2e3081, 0x31b100d28c8, 0xa632e2eb081, 0x21cd00d2ac8, 0x15632e2e3081, 0x21cd00d2ac8, 0x21cd00d2ac8, 0x394a44758409,
   0x5acc44758409, 0xb52252e3081, 0x8e1652e3081, 0x210ac0d54c8, 0xc83a6c61c409, 0x8e1652e3081, 0x8e1652e3081, 0x210d40d2ac8, 0x8ed652e3081, 0x210d40d2ac8, 0x1163662eb081, 0x210d40d2ac8,
   0x210d40d2ac8, 0x5acc44758409, 0xb580d2dc081, 0x573a44718409, 0x573a44718409, 0xb460d2e3081, 0xb460d2e3081, 0xb460d2e3081, 0xea840d44c8, 0x573a44718409, 0xa510e2eb081, 0x15610e2e3081,
   0x110ec0d58c8, 0x15670e2e3081, 0x111ac0d58c8, 0xa570e2eb081, 0x210ac0d54c8, 0x310ac0d44c8, 0xa50cd2dc081, 0xa50cd2dc081, 0x210d40d2ac8, 0x1160cd2dd081, 0x1160cd2dd081, 0x210d40d2ac8,
   0x210d40d2ac8, 0x290d40d28c8, 0xae8ce2dc081, 0x210d40d2ac8, 0x1568ce2dc081, 0x210d40d2ac8, 0x290d40d28c8, 0x1568ce2dc081, 0x1568ce2dc081, 0x211540d2ac8, 0x211540d2ac8, 0x311540d28c8,
   0x210d40d2ac8, 0x290d40d28c8, 0x210d40d2ac8, 0x290d40d28c8, 0x323642eb081, 0xe0ac8d54c8, 0xacc6c798409, 0x8ed642eb081, 0x310d48d28c8, 0x323642eb081, 0xae3642f3081, 0xd0d48d28c8,
   0x290d48d28c8, 0x2e2d48d28c8, 0xaae42dc081, 0xd0d48d28c8, 0x310d48d28c8, 0x352d48d28c8, 0x290d48d28c8, 0x290d48d28c8, 0x290d48d28c8, 0x352d48d28c8, 0x352d48d28c8, 0x193a6c718409,
   0xb570c2eb081, 0x111a58d5cc8, 0x3270c2eb081, 0xe0a58d54c8, 0x310a58d54c8, 0x162e58d5cc8, 0x32acc2dc081, 0xe0d58d28c8, 0x310d58d28c8, 0x310d58d28c8, 0x32acc2dc081, 0xb5acc2dc081,
   0x8d958d28c8, 0x195acc2dc081, 0xb1958d2b08, 0x291958d28c8, 0x2b3958d2d08, 0x290d58d28c8, 0x290d58d28c8, 0x290d58d28c8, 0x290d58d28c8, 0x2e2d58d28c8, 0x2e2d58d28c8, 0x3270c2eb081,
   0xb570c2eb081, 0xe1638d3508, 0x111638d3b08, 0x163638d3b08, 0x290a38d3508, 0xd0a38d3508, 0x290a38d3508, 0x352a38d3508, 0x352a38d3508, 0x14d4c2eb081, 0xaed4c2dc081, 0xe1538d2b08,
   0xaed4c2dc081, 0x311538d2b08, 0x311538d2b08, 0x319538d2b88, 0x3274c2eb081, 0xb474c2eb081, 0xb474c2eb081, 0xe1538d2b08, 0x311538d2b08, 0x311538d2b08, 0xd1938d2b08, 0x291938d2d08,
   0xd1938d2b08, 0x291938d2d08, 0x291938d2d08, 0x299938d2d48, 0x299938d2d48, 0x311538d2b08, 0xe1538d2b08, 0x311538d2b08, 0x311538d2b08, 0x31b538d2988, 0x31b538d2988, 0x311538d2b08,
   0x311538d2b08, 0xe1538d2b08, 0x311538d2b08, 0x311538d2b08, 0x31b538d2988, 0x31b538d2988] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_4 : checkChunk 1 4 2
  [0x31b026828c8, 0x31702682b08, 0x353026828c8, 0x353026828c8, 0x31b1a6828c8, 0x3531a6828c8, 0x3531a6828c8, 0x31560622ac8, 0x31762682b08, 0x31560622ac8, 0x21d50612ac8, 0x21756782b08,
   0x343567428c8, 0x343567428c8, 0xb1a21adc081, 0xc553206e0409, 0xb1ae1adc081, 0x31b63682708, 0x31563742708, 0x32a61adc081, 0xeb53702708, 0x21d53742708, 0x34353702748, 0x34353702748,
   0xa981971c081, 0x3958606e8409, 0xb1b1971d081, 0x21d5c682ac8, 0x2635c682ac8, 0x32a5971c081, 0xeb547828c8, 0x21d54612ac8, 0x21754742d48, 0x26354782ac8, 0xa6a09adc081, 0xcb426828c8,
   0x22b09cdd081, 0xb3b09d1d081, 0xcb5a6828c8, 0x21d5a682ac8, 0x3435a6828c8, 0x3435a6828c8, 0x22ac9adc081, 0xa6ac9adc081, 0xcd62682ac8, 0x311626a2ac8, 0x31762682b08, 0x34362682ac8,
   0x531a6828c8, 0xeb1a6828c8, 0x29d1a6828c8, 0x2991a682cc8, 0x3531a6828c8, 0x3531a6828c8, 0xb5a88ead08, 0xb5a88ead08, 0x31ad48c28c8, 0x352d48c28c8, 0x352d48c28c8, 0x5436c6e8409,
   0xb18e98dd081, 0xb5ac8c2948, 0xb5ac8c2948, 0x22c698dd081, 0xead48c28c8, 0x31ad48c28c8, 0x352d48c28c8, 0x352d48c28c8, 0x22a5995d081, 0xe1538d2b08, 0x311538d2b08, 0x315638c2b08,
   0x22ac98dd081, 0xa6ac98dd081, 0xdcea8c28c8, 0x310ea8ea8c8, 0x2e2f28c28c8, 0x52ea8c28c8, 0xdcea8c28c8, 0x310ea8ea8c8, 0xbdaa8c2948, 0xe8ea8c2cc8] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_6 : checkChunk 1 6 2
  [0x315668c2ac8, 0x333628c2b08, 0x314e58c2ac8, 0x352e28c2ac8, 0x352e28c2ac8, 0x31b548c28c8, 0x319568c2ac8, 0x31ad48c28c8, 0x318d58c2ac8, 0x352d48c28c8, 0x31b548c28c8, 0x319568c2ac8,
   0x333568c2b08, 0x55323ae0409, 0x8ed642dc081, 0x311538d2b08, 0x2a3642dc081, 0xe1538d2b08, 0x311538d2b08, 0xd5ab8c2d08, 0xaae42dc081, 0xe1538d2b08, 0x311538d2b08, 0x31b538c2988,
   0x53938c2b08, 0x3231c35d081, 0xd4ec8c28c8, 0x3235c35c081, 0xead48c28c8, 0x52d48c28c8, 0x195863ae8409, 0xb3b0c35d081, 0x311628eaac8, 0x32b0c2dd081, 0xdce28c2ac8, 0x310e28eaac8,
   0x352e28c2ac8, 0x32acc2dc081, 0xddaa8c28c8, 0xb1aa8ead08, 0xb9aa8c2d48, 0x52ea8c28c8, 0x32b0c2dd081, 0xb3b0c35d081, 0xe1628eaac8, 0x311628eaac8, 0x333628c2b08, 0x52e28c2ac8,
   0xdce28c2ac8, 0x290e28eacc8, 0x352e28c2ac8, 0x352e28c2ac8, 0x2ad4c2dc081, 0xaed4c2dc081, 0xddaa8c28c8, 0xb1aa8ead08, 0xb9aa8c2d48, 0x52ea8c28c8, 0xdcea8c28c8, 0x310ea8ea8c8,
   0xd8ea8c2cc8, 0x352ea8c28c8, 0x63628c2ac8, 0xe1628eaac8, 0x311628eaac8, 0xbb628c2d08, 0x333628c2b08, 0xc89ae88e0409, 0xae94971c081, 0x1956081ab08, 0x1e36081ab08, 0x1e36081ab08,
   0xc542e88e0409, 0xae8c9b1c081, 0x3155881ab08, 0x3155881ab08, 0x32a5971c081, 0xead081a708, 0x31ad081a708, 0x352d081a708, 0x352d081a708, 0xa981971c081, 0xa995971c081, 0x8cd581a708,
   0xb5a0971c081, 0x8ae281a708, 0xaed4971c081, 0x8ae281a708, 0xb5ac9d1c081, 0x8d5a81ab08, 0x8d9a81ab08] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_8 : checkChunk 1 8 2
  [0x3235d31c081, 0xe0f5b1a708, 0x3231d31d081, 0xe0d5b1a708, 0x310d5b1a708, 0x194a6b8e0409, 0xb394d31c081, 0x310eab1a708, 0x13d4d31c081, 0xe0eab1a708, 0x310eab1a708, 0x328cd31c081,
   0x8d9ab1ab08, 0x310eab1a708, 0x3111ab1ab08, 0x3294d31c081, 0xb394d31c081, 0xe0eab1a708, 0x310eab1a708, 0x310eab1a708, 0xe0eab1a708, 0x310eab1a708, 0x13d0d31d081, 0x83d0d318a81,
   0xe0f2b1a708, 0xc0f2b1a748, 0xe0f2b1a708, 0xe0f2b1a708, 0xe0f2b1a708, 0x8d9ab1ab08, 0x8d9ab1ab08, 0xc19ab1ad48, 0xc899606e8409, 0x72b1c65d081, 0x3155881ab08, 0x3155881ab08,
   0x2a31c65d081, 0x17231c65e081, 0xe55881ab08, 0x3155881ab08, 0x3155881ab08, 0x3155881ab08, 0x2a2e4a5c081, 0xd4e081a708, 0xc553206e0409, 0xb5a5c65c081, 0x19d5081ab08, 0x1995081ad48,
   0x32a5c65c081, 0x195a5c65c081, 0xead081a708, 0x29cd081a708, 0x298d081a748, 0x2e2d081a708, 0x32a5c65c081, 0xeb5081a708, 0x19d5081ab08, 0x1995081ad48, 0x1e35081ab08, 0x352d081a708,
   0xead081a708, 0x29cd081a708, 0x298d081a748, 0x352d081a708, 0x352d081a708, 0x72a2465c081, 0x17222465c081, 0x8cd481a748, 0x84ec81a748, 0xb5a6465c081, 0x195a6465c081, 0x8cd481a748,
   0x8d5481a748, 0x8cd481a748, 0x56c2c65c081, 0x17222c65c081, 0x8ae281a708, 0x56d2c65d081, 0x17232c65e081, 0x8d5a81ab08, 0x8ae281a708, 0x8d5a81ab08, 0x8d9a81ab08, 0x72a1c65c081,
   0x8b6281a708, 0x8ae281a708, 0x8ae281a708, 0x72b1c65d081, 0x8d5a81ab08, 0x8d9a81ab08, 0x8d9a81ab08, 0x8ae281a708, 0xb5a5c65c081, 0x8daa81a708, 0x8cea81a708, 0x8cea81a708,
   0x8d5a81ab08] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_10 : checkChunk 1 10 2
  [0x222ed85d081, 0xe0f5b1a708, 0x5436c6e8409, 0xb386d85d081, 0x19115b1ab08, 0x22c6d85d081, 0x193a64a5c081, 0xe0d5b1a708, 0x310d5b1a708, 0x3286d85d081, 0xe115b1a708, 0x19115b1ab08,
   0x310d5b1a708, 0xe0d5b1a708, 0x310d5b1a708, 0x322e585d081, 0xe0eab1a708, 0x13c6585d081, 0xe11ab1ab08, 0x3111ab1ab08, 0x3111ab1ab08, 0xe11ab1ab08, 0x3111ab1ab08, 0x310eab1a708,
   0xe0eab1a708, 0x3285d85d081, 0xb585d85e081, 0xe132b1a708, 0x19132b1ab08, 0xe0f2b1a708, 0xe0f2b1a708, 0xe0f2b1a708, 0x3111ab1ab08, 0xe11ab1ab08, 0x3111ab1ab08, 0x322e585d081,
   0x8daca9a748, 0x210eca9a748, 0x13c6585d081, 0x8d9ca9a948, 0x2119ca9ad48, 0x13c6585d081, 0x1822e5858a81, 0x8d9ca9a948, 0x2119ca9ad48, 0x8d9ca9a948, 0x8d9ca9a948, 0x2119ca9ad48,
   0x8d9ca9a948, 0x8d9ca9a948, 0x8d9ca9a948, 0x2119ca9ad48, 0x329ad85d081, 0x8d9ca9a948, 0x8d9ca9a948, 0x8d9ca9a948, 0x210eca9a748, 0x3286d85d081, 0x8d9ca9a948, 0x8d9ca9a948,
   0x8d9ca9a948, 0x8d9ca9a948, 0x3295d85e081, 0xe11aa9ab08, 0x3111aa9ab08, 0x2235d85e081, 0x18235d858881, 0xe11aa9ab08, 0x3111aa9ab08, 0x3111aa9ab08, 0xe11aa9ab08, 0x3111aa9ab08,
   0x2235d85e081, 0x8ba2a9a708, 0x310e2a9a708, 0x3111aa9ab08, 0x3111aa9ab08, 0xe11aa9ab08, 0x3111aa9ab08, 0x3111aa9ab08, 0xe11aa9ab08, 0x3111aa9ab08, 0x3111aa9ab08, 0xe11aa9ab08,
   0xe11aa9ab08, 0x8ba2a9a708, 0x8ba2a9a708, 0x3111aa9ab08, 0xe11aa9ab08, 0x3111aa9ab08, 0x3111aa9ab08, 0xe11aa9ab08, 0xe11aa9ab08] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_12 : checkChunk 1 12 2
  [0x15421cc73081, 0x15421cc73081, 0x323057054c8, 0x9ea64a73081, 0x21c9c7454c8, 0x19aa44a43881, 0x2529c7464c8, 0x3429d7054c8, 0x589960758409, 0x466360758409, 0x9cc6ca6b081, 0x9cc6ca6b081,
   0x21c9c7454c8, 0x15ac6cc43881, 0x2529c7464c8, 0x2529c7464c8, 0xcd586501c409, 0x54a0caf3081, 0x3270c2eb081, 0x15670c2f3081, 0xeaa3785508, 0x15670c2f3081, 0x31aa3615508, 0x29ca3616508,
   0x1aa70c2c3881, 0x352a3744588, 0x2c2a3786548, 0x352a3744588, 0x1568098f3081, 0x154809cf3081, 0x323057054c8, 0x1568098f3081, 0x21c847454c8, 0x154809cf3081, 0x252847464c8, 0x1518298f3081,
   0x252847464c8, 0x342857054c8, 0x191b31ae3081, 0x323667444c8, 0x191b31ae3081, 0x31aa06144c8, 0x191b31ae3081, 0x352a67444c8, 0x342a57454c8, 0x1568698f3081, 0x31b606144c8, 0x154869cf3081,
   0x323667444c8, 0x323667444c8, 0xcca57454c8, 0x31aa06144c8, 0x342a57454c8, 0x352a67444c8, 0x342a57454c8, 0x352a67444c8, 0xb1a218e3081, 0xc55318b18409, 0xa9d618e3081, 0x31aa3615508,
   0x352a3744588, 0x2a6618e3081, 0xeaa3785508, 0x31aa3615508, 0x352a3744588, 0x352a3744588, 0x394a58958409, 0xb1819b2b081, 0x395858918409, 0xb5859d2b081, 0x156859973081, 0x21dac6154c8,
   0x223ac7854c8, 0x32a59b23081, 0xdcac7044c8, 0xdcac7044c8, 0x21cac6154c8, 0x252ac7864c8, 0x262ac7854c8, 0x5acc58958409, 0xb58098eb081, 0xb56098e3081, 0xeb427044c8, 0x395858918409,
   0x5ad858918409, 0xb5b09ce3081, 0x190b09ac3881, 0x31b626244c8, 0x31762744548, 0x2a709ae3081, 0xae709ae3081, 0xeb627844c8, 0x150709cc3881, 0xcd627464c8, 0x31b626244c8, 0x162709cf3081,
   0xc762746548, 0x31762744548, 0xc762746548, 0x329498eb081, 0xb4949ceb081, 0xeb1a7054c8, 0x1909498c3881, 0x31b1a7054c8, 0x29d1a7064c8, 0x9c949d6b081, 0x3191a7454c8, 0x2991a7864c8,
   0x2991a7864c8, 0x631a7054c8, 0xeb1a7054c8, 0xdd1a7064c8, 0x29d1a7064c8, 0xd91a7464c8, 0x2991a7864c8, 0xdd1a7064c8, 0x29d1a7064c8, 0x474344758409, 0x8c82e2eb081, 0xa89d04718409,
   0x8d6252e3081, 0x1562262e3081, 0x9e22d323081, 0x21a84cc54c8, 0x15610e2e3081, 0x9d10d323081, 0x8e12d2e3081, 0x31a224c44c8, 0x9db0e323081, 0x8db362e3081, 0x31ae24c44c8, 0x15670e2e3081,
   0x8e72d2e3081, 0x31b624c44c8, 0xbca58c5508, 0x31aa6ac44c8, 0x31aa6ac44c8, 0x549b04718409, 0xb52252e3081, 0x9e166363081, 0x8e1652e3081, 0x31a234c3508, 0x8e7652e3081, 0x31b634c3508,
   0x31aa38c3508, 0x31aa38c3508, 0x394a44758409, 0xb521b323081, 0x15611b323081, 0x8d11b323081, 0x21c2c4c54c8, 0x8db1b323081, 0x21cec4c54c8, 0xbcacac4548, 0x21caccc54c8, 0x5acc44758409,
   0xb580b32b081, 0x573a44718409, 0xb460d2e3081, 0xb460d2e3081, 0xd8c24c44c8, 0x11614e2eb081, 0xbc2a4c5508, 0x9e14d323081, 0x21c2a4c54c8, 0x11614e2eb081, 0x21c2a4c54c8, 0x21c2a4c54c8,
   0x9e94e32b081, 0x21cea4c54c8, 0x19494b36b081, 0x21cea4c54c8, 0x21cea4c54c8, 0x11674e2eb081, 0xbd2a4c5508, 0x11674e2eb081, 0x3192a4c54c8, 0x3192a4c54c8, 0xccea4c54c8, 0x21cea4c54c8,
   0x21cea4c54c8, 0x8e72c2eb081, 0x31b628c3508, 0x31aa68c54c8, 0x31aa68c54c8, 0x8e72c2eb081, 0x31b638c3508, 0x31aa38c3508, 0x31aa38c3508, 0x310ac8d54c8, 0x19474c2eb081, 0xbdaa8c5508,
   0xbdaa8c5508, 0x318ea8c54c8, 0x318ea8c54c8, 0x9cd4c36b081, 0x31ae24c44c8, 0x19474c2eb081, 0x31b624c44c8, 0xcae24c54c8, 0x31ae24c44c8, 0x21cea4c54c8, 0x21cea4c54c8, 0xbd2a4c5508,
   0x3192a4c54c8, 0x31b634c3508, 0x31b634c3508, 0x3112b4eb508, 0x21cec4c54c8, 0xdcec4c44c8, 0x21cec4c54c8, 0x21cec4c54c8, 0x21cec4c54c8, 0xbdac4c4548, 0x21dac4c54c8, 0x9cd4c36b081,
   0x31ae24c44c8, 0x29ce24c44c8, 0x19474c2eb081, 0xbb624c6508, 0x31b624c44c8, 0xcae24c54c8, 0x29ce24c44c8, 0x29ce24c44c8, 0x29ce24c44c8, 0xbb624c6508, 0x31b624c44c8] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_14 : checkChunk 1 14 2
  [0xc6b52b6a0049, 0x46d2d8918409, 0x191b19b23081, 0x3235881b508, 0xc542d8958409, 0x9eb09b23081, 0x31a9881b508, 0x3529881b508, 0xc552d8918409, 0xb5a59d23081, 0x190a59b03a81, 0x19b6081e508,
   0xb5a59d23081, 0x1a36081e508, 0x1a36081e508, 0x32669b23081, 0xeaa081b508, 0x19aa081d508, 0x1d2a081e508, 0x1d2a081e508, 0x395858918409, 0xb1819b2b081, 0xb5a59d23081, 0x8ca581b508,
   0x5ad858918409, 0x9ea09b23081, 0xae609b23081, 0x8ae281d508, 0x5ad858918409, 0x9eb09b23081, 0xae709b23081, 0x8b5a81b508, 0x98d49d03a81, 0x8b5a81b508, 0x8b9a81b508, 0x4752c5918409,
   0x8da1b323081, 0x8e62d323081, 0x9e22d323081, 0x19ca811d508, 0x9db0e323081, 0x8db1b323081, 0x19d2811d508, 0x8e72d323081, 0x310ea11d508, 0x19ca811d508, 0x19ca811d508, 0x8d11b323081,
   0x190b511d508, 0x8db1b323081, 0x1913511d508, 0x190b511d508, 0x9e14d323081, 0x3111a11b508, 0x11614b32b081, 0x3111a11b508, 0x2911a11b508, 0x9ed4d323081, 0x3111a11b508, 0x116d4b32b081,
   0x3111a11b508, 0x2911a11b508, 0x11674e32b081, 0x3115a11b508, 0x3115a11b508, 0x2911a11b508, 0x2911a11b508, 0x1913551d508, 0x3111d51b508, 0x3115c51b548, 0x3115c51b548, 0x3115c51b548,
   0x9dd0d323081, 0x1912a51d508, 0x1912a51d508, 0x310ea51d508, 0x310ea51d508, 0x2911a51b508, 0x2911a51b508, 0x3115a51b508] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_16 : checkChunk 1 16 2
  [0x46d320798409, 0x9e32ca6b081, 0x19aa081d508, 0x1d2a081e508, 0x46d320798409, 0xb466ca6b081, 0x15466cc73081, 0x19b6081e508, 0x1a36081e508, 0x32664a6b081, 0x15466cc73081, 0xeaa081b508,
   0x15466cc73081, 0x19aa081d508, 0x29ca081b508, 0x1aa644a43881, 0x1d2a081e508, 0x2e2a081b508, 0x352a081b508, 0x589960758409, 0xa89960798409, 0x9c22ca6b081, 0x9e32ca6b081, 0xb466ca6b081,
   0x15466cc73081, 0x8ca581b508, 0x5ad86061c409, 0x72624a6b081, 0x15a224c73081, 0x9e224a6b081, 0x8ae281d508, 0x98364c43a81, 0x8ae281d508, 0xb5664c6b081, 0x8b5a81b508, 0x8b9a81b508,
   0x8b9a81b508, 0x46d320798409, 0x56b1ca73081, 0x31ae041d508, 0x352e041c588, 0x3231ca6b081, 0xeae041d508, 0xcce041e548, 0x342e041d588, 0x342e041d588, 0x46d320798409, 0xc553a061c409,
   0x9ea64a73081, 0x190a5ca43881, 0x31ae041d508, 0x2c2e041e548, 0x46d320798409, 0xb466ca6b081, 0x15466cc73081, 0x19b6041e508, 0x1c36041e548, 0x32664a6b081, 0x15466cc73081, 0xeae041d508,
   0x15466cc73081, 0xcce041e548, 0x29ce041e508, 0x1aa644a43881, 0x342e041d588, 0x2c2e041e548, 0x2c2e041e548, 0x14a5ca73081, 0x19aa44a43881, 0xeb1841b508, 0x190a5ca43881, 0x31b1841b508,
   0x29d1841b508, 0x19aa44a43881, 0x3531841b508, 0x2e31841b508, 0x3531841b508, 0x32664a6b081, 0xeb1841b508, 0xdd1841b508, 0x31b1841b508, 0x3531841b508, 0x3531841b508, 0x3531841b508,
   0xeb1841b508, 0xdd1841b508, 0x29d1841b508, 0x3531841b508, 0x3531841b508, 0x3531841b508, 0x3531841b508, 0x72624a6b081, 0x15a224c73081, 0x8cec41c548, 0x8cec41c548, 0xb5664c6b081,
   0x150664c43a81, 0x8cec41c548, 0x8d5c41b548, 0x8d9c41b548, 0x2ad860798409, 0x5ac2ca6b081, 0x7262ca6b081, 0x15a22cc73081, 0x8cec41c548, 0x5ad2ca6b081, 0x8cec41c548, 0x150c6cc43881,
   0x8d5c41b548, 0x8d5c41b548, 0x8d9c41b548, 0x190a5ca43881, 0x54a1ca73081, 0x8ae241d508, 0x54a1ca73081, 0x8b1a41b508, 0x8ae241d508, 0x8ae241d508, 0x56b1ca73081, 0x8ae241d508,
   0x8ae241d508, 0x190a5ca43881, 0xb0a5ca43881, 0x8ae241d508, 0xb0a5ca43881, 0x8b6241b508, 0x8ae241d508, 0x8ae241d508, 0x8b1a41b508, 0x8b1a41b508, 0x8b1a41b508, 0xa54344798409,
   0x5581b86b081, 0x15681b873081, 0x31ac211d508, 0x55625863081, 0x55625863081, 0x19d2811d508, 0xa89d04718409, 0x15621b863081, 0x15621b863081, 0x19ca811d508, 0x15621b863081, 0xcc9811b548,
   0x15621b863081, 0x19ca811d508, 0x29c9811b508, 0x5695b86b081, 0x310ea11d508, 0x19035b843881, 0x19ca811d508, 0xcca811b548, 0x19ca811d508, 0x15685b873081, 0x31b1811b508, 0x15685b873081,
   0x31b1811b508, 0x29d1811b508, 0xdd1811b508, 0x31b1811b508, 0x31b1811b508, 0x195a5b863081, 0xcc9811b548, 0x195a5b863081, 0x31a9811b508, 0x29c9811b508, 0xcc9811b548, 0x29c9811b508,
   0x29c9811b508, 0x56163863081, 0x190ac11c548, 0x190ac11c548, 0x190ac11c548, 0x156063863081, 0x3109c11b548, 0x156063863081, 0x3109c11b548, 0x2909c11b548, 0x3115c11b548, 0x3115c11b548,
   0x195a63863081, 0x3109c11b548, 0x2909c11b548, 0x2909c11b548, 0x2909c11b548, 0x509ab843881, 0x1912a11d508, 0x310ea11d508, 0xc0ea11e548, 0x15606b863081, 0xc15a11b548, 0x15606b863081,
   0x3111a11b508, 0x2911a11b508, 0x15686b873081, 0x3111a11b508, 0x2911a11b508, 0xd11a11b508, 0x3111a11b508, 0xd11a11b508, 0x2911a11b508, 0x5615b863081, 0xc1aa11b548, 0x5615b863081,
   0x1912a11d508, 0x1912a11d508, 0x5695b86b081, 0x310ea11d508, 0x310ea11d508, 0x19035b843881, 0xc1aa11b548, 0x191aa11d508, 0xc0ea11e548, 0x310ea11d508, 0xc15a11b548, 0xc15a11b548,
   0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0x2911a11b508, 0xd11a11b508, 0x2911a11b508, 0x2911a11b508, 0xc15a11b548,
   0xc15a11b548, 0x3115a11b508, 0x3115a11b508, 0x190acb1c548, 0x190acb1c548, 0xa19cb1b548, 0xa19cb1b548, 0x190365843a81, 0x3109cb1b548, 0x3109cb1b548, 0x3109cb1b548, 0x3109cb1b548,
   0x3111ab1b508, 0x3111ab1b508, 0x191aab1c548, 0x310eab1c548, 0x3111ab1b508, 0x3111ab1b508, 0xc19ab1b548, 0xc19ab1b548, 0x3115c51b548, 0x3115c51b548, 0x2919c51b548, 0x3115c51b548,
   0x2911a51b508, 0xd11a51b508, 0xd11a51b508, 0x2911a51b508, 0xe0f551d508, 0xc1aab1b548, 0x2911d51b508, 0x2911d51b508, 0xc19d51b588, 0x2919d51b508, 0x310ea51d508, 0xc1aa51b548,
   0x2911a51b508, 0x3111a51b508, 0xd11a51b508, 0x3111a51b508, 0xc15a51b548, 0xc15a51b548] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_18 : checkChunk 1 18 2
  [0x316aeb03508, 0x342abb03548, 0x323652e3081, 0xe0abb13508, 0x310abb13508, 0x3231d323081, 0xe6b5b03508, 0xc6b5b03588, 0x631ab03508, 0xeb1ab03508, 0x31b1ab03508, 0x3172a503508,
   0xc7aa503548, 0xc7aa503548, 0x31b1a503508, 0x3531a503508, 0x323a52e3081, 0xddab503508, 0x532b503508, 0xb5875718409, 0x8dd1d323081, 0xe735503508, 0x3231d323081, 0xe6b5b03508,
   0xc6b5b03588, 0xad5d323081, 0xe11d51b508, 0x3111d51b508, 0x631d503508, 0x14d4d2e3081, 0xe15c51b548, 0x3115c51b548, 0x1d9c503548, 0x15d0d2e3081, 0x9dd0d323081, 0xd72a503508,
   0x3172a503508, 0x532a503508, 0xd72a503508, 0xd72a503508, 0x531a503508, 0xeb1a503508, 0x29d1a503508] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_20 : checkChunk 1 20 2
  [0x316aeb03508, 0x316aeb03508, 0x316aeb03508, 0x31a9eb03508, 0x31a9eb03508, 0x5632c718409, 0x8ed652e3081, 0x310abb13508, 0x323652e3081, 0xe0abb13508, 0x310abb13508, 0xad652e3081,
   0xe0abb13508, 0x310abb13508, 0x62abb03508, 0x14d4d2e3081, 0xe09cb13548, 0x3109cb13548, 0x629cb03548, 0x323652e3081, 0x8daab1b508, 0x631ab03508, 0x14d4d2e3081, 0x9ed4d323081,
   0x8daab1b508, 0xc7aab03548, 0x632ab03508, 0xe72ab03508, 0x3172ab03508, 0x1b9ab03508, 0x8b9ab1b508, 0xcd9ab03548, 0x3172a503508, 0x3532a503508, 0xc7aa503548, 0xc7aa503548,
   0x31b1a503508, 0x3531a503508, 0xcd5a503548, 0x3435a503548, 0xad63363081, 0xddab503508, 0x532b503508, 0xad63363081, 0xddab503508, 0x532b503508, 0x6373503508, 0x2ad4b323081,
   0xe15c51b548, 0x3115c51b548, 0x2ad4b323081, 0xe15c51b548, 0xe15c51b548, 0x1d9c503548, 0x635c503548, 0x635c503548, 0xad63363081, 0xd72a503508, 0x532a503508, 0xad63363081,
   0xeb1a503508, 0x531a503508, 0x531a503508, 0x2ad4b323081, 0xdd2b503508, 0x3112b52b508, 0x2ad4b323081, 0xddab503508, 0xcdab503548, 0x532b503508, 0x5333503508, 0x6373503508,
   0x532a503508, 0xd72a503508, 0x3172a503508, 0x53aa503508, 0xd7aa503508, 0xc7aa503548, 0x531a503508, 0xeb1a503508, 0x31b1a503508, 0x635a503508, 0xeb5a503508, 0xcd5a503548] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_22 : checkChunk 1 22 2
  [0xd5875918409, 0x8dd1d323081, 0x3231d323081, 0xe0b5b1b508, 0xad5d323081, 0xe11d51b508, 0x2911d51b508, 0x1ad4d323081, 0xe15c51b548, 0x2919c51b548, 0x1ad0d323081, 0x9dd0d323081,
   0xd12a51b508, 0x3112a51b508, 0xd12a51b508, 0x2911a51b508, 0xd11a51b508, 0x2ad4b323081, 0xe15c51b548, 0x2ad4b323081, 0xe15c51b548, 0x2919c51b548, 0x3115c51b548, 0x3115c51b548,
   0x1ab89b23081, 0xd12a51b508, 0x3112a51b508, 0x1ab89b23081, 0xd11a51b508, 0x2911a51b508, 0x2911a51b508, 0x2ad4b323081, 0xe13551b508, 0x2ad4b323081, 0x8daab1b508, 0x2913551b508,
   0x2911d51b508, 0x2919d51b508, 0x3112a51b508, 0xd12a51b508, 0xd1aa51b508, 0xd1aa51b508, 0x2911a51b508, 0xd11a51b508, 0x3115a51b508, 0xe15a51b508] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_24 : checkChunk 1 24 2
  [0x5632c718409, 0x9e365863081, 0x1a365863081, 0xd0b3d63588, 0x1ac65863081, 0xd0b3d63588, 0x210b3d63548, 0x1a3ad863081, 0x8772d63548, 0x8d1ad63548, 0x3235d863081, 0xb035d863a81,
   0x8732d63548, 0x8732d63548, 0x8732d63548, 0x8d1ad63548, 0x8d1ad63548, 0x2a363863081, 0xe133563548, 0xe133563548, 0x32a63863081, 0xe133563548, 0xe133563548, 0x8da3563548,
   0x32ba3a63081, 0xe132563548, 0xe132563548, 0x16c6b863081, 0xe11a563548, 0x3111a563548, 0x3111a563548, 0x16d5d863081, 0xe133563548, 0x323ab863081, 0xe133563548, 0xe133563548,
   0x31163563548, 0x8da3563548, 0xe132563548, 0xe132563548, 0xe132563548, 0xe132563548, 0x3111a563548, 0xe11a563548, 0x3111a563548, 0xe11a563548] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_26 : checkChunk 1 26 2
  [0x1a3a6a63081, 0xe0abb13508, 0x1aa66a63081, 0xe12bb13508, 0x310abb13508, 0xe0abb13508, 0x2a31ea63081, 0xe0b5b13508, 0x14a5ea63081, 0xe11db13508, 0x3109db13508, 0xe09db13508,
   0x310abb13508, 0xe0abb13508, 0xe133b13508, 0xe133b13508, 0x310abb13508, 0x32a63a63081, 0xe133b13508, 0xe0b3b13508, 0xe0b3b13508, 0xe133b13508, 0x32b1ba63081, 0xe135b13508,
   0xe0b5b13508, 0x32a5ba63081, 0xb4a5ba63081, 0xe11db13508, 0x32a5ba63081, 0xe11db13508, 0x3109db13508, 0xe09db13508, 0x3111db13508, 0xe11db13508, 0x3111db13508, 0x16d2ba63081,
   0xe12bb13508, 0x310abb13508, 0xe133b13508, 0xe133b13508, 0xe133b13508, 0x3112bb13508, 0xe12bb13508, 0xe133b13508, 0xe133b13508, 0xe133b13508, 0xe133b13508, 0xe133b13508] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_28 : checkChunk 1 28 2
  [0x1aa66a63081, 0xe1638d3508, 0x2a666a63081, 0xae666a63081, 0xd0a38d3508, 0x290a38d3508, 0xd0a38d3508, 0x1a3a6a63081, 0xd0a38d3508, 0x290a38d3508, 0x311638d3508, 0x290a38d3508,
   0xd0a38d3508, 0x2a31ea63081, 0xe0ac8d3548, 0x310ac8d3548, 0xe1748d3548, 0x290b48d3548, 0xe0b48d3548, 0x14a5ea63081, 0x8da58d3508, 0x290a58d3508, 0xe0a58d3508, 0x290a58d3508,
   0x291a58d3508, 0x311638d3508, 0xe1638d3508, 0x290a38d3508, 0xd0a38d3508, 0xd0a38d3508, 0x290a38d3508, 0xd0a38d3508, 0x311638d3508, 0x290a38d3508, 0xd0a38d3508, 0x290a38d3508,
   0xe1738d3508, 0x290b38d3508, 0xd0b38d3508, 0x8dac8d3548, 0x310ac8d3548, 0xe1748d3548, 0xe1748d3548, 0xe1748d3548, 0x290b48d3548, 0xe0b48d3548, 0x291a58d3508, 0x8da58d3508,
   0x291a58d3508, 0x291a58d3508, 0x8b66cd3508, 0x8b66cd3508, 0x8b66cd3508, 0x311638d3508, 0xe1638d3508, 0x311638d3508, 0x290a38d3508, 0xd0a38d3508, 0x311638d3508, 0x290a38d3508,
   0x589b23143409, 0xc6c6d48d0049, 0x589b23143409, 0xd4344c68681, 0xd4344c68681, 0x16363744688, 0x46d323183409, 0x85a64670681, 0xb5a44644681, 0x21c9c686a88, 0xf2a44a44681, 0x2529c686a88,
   0x3429d685888, 0x6b5865183409, 0x42b0c770681, 0x6a6a66143409, 0x42d4c768681, 0x14270c370681, 0xeb53704688, 0x39465c143409, 0x54971c103409, 0xb5841728681, 0xc8995d103409, 0xb1b01720681,
   0x21c9c686a88, 0x2529c686a88, 0x2529c686a88, 0xc6c6d48d0049, 0x47435c143409, 0x1518c1d30681, 0x16363744688, 0xc5435c143409, 0x47435c143409, 0xb18c1b28681, 0x1518c1d30681, 0x31aa3684688,
   0x1518c1d30681, 0x352a3684688, 0x2c2a3686688, 0xc5435c143409, 0xb5841728681, 0xd6841b28681, 0x31b13705688, 0xd4841d68681, 0x31913745688, 0x31715745888, 0x1aa641720681, 0xb5641720681,
   0xeb53704688, 0x115641728681, 0x21d53746688, 0x21d53746688, 0x154641760681, 0x31953744688, 0x31953744688, 0x162641770681, 0x21754786a88, 0x21754786a88, 0x21754786a88, 0x39465c143409,
   0x5ac65c143409, 0x86a61760681, 0x81d61760681, 0x86a61760681, 0x86661760681, 0xeb54704688, 0x5ac65c143409, 0x86949728681, 0x85709720681, 0x85709720681, 0xea84684688, 0x85709720681,
   0xea9c685888, 0x5ad85e103409, 0x868c9b28681, 0x86ac9b20681, 0x86ac9b20681, 0xdcac684688, 0x868c9b28681, 0xeb54704688, 0x21d94745688, 0xdd94704688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_30 : checkChunk 1 30 2
  [0x8b134e3880249, 0x1d6269c710049, 0x46d31c103409, 0xd1b81960681, 0xc5aa9cb10049, 0x54971c103409, 0xd6345860681, 0xd5385860681, 0x152c48c6888, 0x53635c143409, 0x8ea43960681, 0x52d39c183409,
   0x8ea43960681, 0xae843870681, 0x310a30e3a88, 0x1d6269c710049, 0x39565c103409, 0x6b4a74143409, 0x428cb968681, 0x6b6a6c103409, 0x5614b960681, 0xd6149960681, 0x21c134c3a88, 0x6b6a6c103409,
   0x56d4b960681, 0xd6d49960681, 0x31b134c3888, 0x1a2749968681, 0x21d534c3a88, 0x21d534c3a88, 0x3b571d710049, 0x46d31c103409, 0x191ac1960681, 0x133ac8c5888, 0xc5435c143409, 0xb18c1968681,
   0x310ab8eb888, 0x332ac8c5888, 0xc5531c103409, 0x86a61960681, 0xd6a41960681, 0x31b538c3888, 0xd5a419a0681, 0x31b538c3888, 0x31b538c3888, 0x172641960681, 0xead48c5888, 0x31ad48c5888,
   0x31ad48c5888, 0x31ad48c5888, 0x356a5c103409, 0x86a61960681, 0xd6a61960681, 0x31b538c3888, 0x31b538c3888, 0x142661960681, 0xeb538c3888, 0x31b538c3888, 0x352a38c3a88, 0x356a5c103409,
   0x576a5c103409, 0x86ac9960681, 0x195ac99a0681, 0x11dac8c3888, 0x133ac8c5888, 0x182ac9960681, 0x86ac9960681, 0xdcac8c3888, 0x310ac8eb888, 0x332ac8c5888, 0x182ac9960681, 0x86ac9960681,
   0xeb548c3888, 0x195ac99a0681, 0x31b548c3888, 0x31b548c3888, 0x195ac99a0681, 0x31b548c3888, 0x31b548c3888, 0xbd548c6888, 0x62d48c5888, 0xead48c5888, 0x29cd48c6888, 0x31ad48c5888,
   0x29cd48c6888, 0xc5aa9cb10049, 0x2a4a73143409, 0x464373143409, 0x8d8c3328681, 0xea946304681, 0x152c48c6888, 0xa6269c710049, 0x5c6269c710049, 0x589b2b103409, 0x889b33143409, 0x8d705320681,
   0x10a746328681, 0x13305cc5888, 0xc89b2b103409, 0x589b2b103409, 0xb52c3320681, 0x509973143409, 0xa62c3368681, 0x1152c3328681, 0x21c83ac3a88, 0xb11983b83409, 0xe2306368681, 0x12a2c3330681,
   0x23284ac6a88, 0x1622c3370681, 0x34283ac3888, 0x23284ac6a88, 0x47396b103409, 0x8db03320681, 0x8d705320681, 0xa6303368681, 0x310a30e3a88, 0x46b32b103409, 0xa6303368681, 0x8ab333143409,
   0x8db03320681, 0x8db03320681, 0x21c134c3a88, 0xa6b03370681, 0x8db03320681, 0x21cd44c6a88, 0xab4343983409, 0x8d705320681, 0x8d705320681, 0x31b134c3888, 0xa6303368681, 0x21cd44c6a88,
   0x156303320681, 0x21cd44c6a88, 0x21cd44c6a88, 0x2a4a73143409, 0x5acc43943409, 0x862e3360681, 0x8e163360681, 0x210ac0ebc88, 0xab3873103409, 0x8e163360681, 0x8e163360681, 0x21c144c3a88,
   0x8ed63360681, 0x21cd44c6a88, 0x116363368681, 0x21cd44c6a88, 0x21cd44c6a88, 0x5acc43943409, 0x858cb328681, 0x5acc43943409, 0x5acc43943409, 0x8570d320681, 0x8570d320681, 0x8570d320681,
   0xea848c3888, 0x52b873143409, 0xa610b368681, 0x15610b320681, 0x11c2c8c3888, 0x15670e320681, 0x11dac8c3888, 0xa670e368681, 0x210ac0ebc88, 0x310ac0eb888, 0xa60cb368681, 0xa60cb368681,
   0x21c144c3a88, 0x1150cb328681, 0x1150cb328681, 0x21c144c3a88, 0x21c144c3a88, 0x29c144c3888, 0xae8cb330681, 0x21cd44c6a88, 0x1568cb330681, 0x21cd44c6a88, 0x29cd44c6888, 0x1568cb330681,
   0x1568cb330681, 0x21d544c3a88, 0x21d544c3a88, 0x31b544c3888, 0x21cd44c6a88, 0x29cd44c6888, 0x21cd44c6a88, 0x29cd44c6888, 0x3b571d710049, 0x589b23143409, 0x8c744368681, 0x133ac8c5888,
   0xc89b23143409, 0xb4344368681, 0xac3443b0681, 0x310ab8eb888, 0xea3443b0681, 0x332ac8c5888, 0x352ab8c3888, 0x46d323183409, 0x8e704368681, 0x8e704368681, 0x31b538c3888, 0x31b538c3888,
   0xf2304368681, 0xead48c5888, 0x31ad48c5888, 0x31ad48c5888, 0x31ad48c5888, 0x31ad48c5888, 0x2a6a63143409, 0x86364368681, 0x310ac8eb888, 0x332ac8c5888, 0xc2364368681, 0xead48c5888,
   0x31ad48c5888, 0x31ad48c5888, 0x2a6a63143409, 0x426a63b43409, 0x8474c368681, 0x19474c368681, 0x11dac8c3888, 0x133ac8c5888, 0x18274c368681, 0x8474c368681, 0xdcac8c3888, 0xac74c3b0681,
   0x310ac8eb888, 0x310ac8eb888, 0x1aa74c384681, 0x352ac8c3888, 0x332ac8c5888, 0x352ac8c3888, 0x84acc370681, 0x84acc370681, 0xeb548c3888, 0x190acc344681, 0x31b548c3888, 0x31b548c3888,
   0xbd548c6888, 0x62d48c5888, 0xead48c5888, 0x29cd48c6888, 0x29cd48c6888, 0x29cd48c6888, 0x29cd48c6888, 0xc89963143409, 0x8e704368681, 0x311634e3a88, 0x333664c4a88, 0xf2304368681,
   0xdce04e4a88, 0x310e54e4a88, 0x352e64c4a88, 0x352e64c4a88, 0x46d323183409, 0x8cd44368681, 0xa8d4c384681, 0x310e54e4a88, 0x352e64c4a88, 0x46d323183409, 0x46d323183409, 0x8c744368681,
   0x8c744368681, 0x311634e3a88, 0x333664c4a88, 0xf2344368681, 0xb4344368681, 0xdce04e4a88, 0xac3443b0681, 0x310e54e4a88, 0x290e54e4c88, 0x1aa344384681, 0x352e64c4a88, 0x2e2e54c4c88,
   0x352e64c4a88, 0x8cac4370681, 0xead44c5888, 0x21cd44c6a88, 0x21cd44c6a88, 0x342d54c5888, 0x252d44c6a88, 0x8cac4370681, 0x8cac4370681, 0xeb134c3888, 0x8cac4370681, 0x31b134c3888,
   0x29d134c3888, 0x18aac4344681, 0x333154c5888, 0x2b3154c6888, 0x2b3154c6888, 0x62d44c5888, 0x252d44c6a88, 0x21cd44c6a88, 0x21cd44c6a88, 0x2c2d54c6888, 0x252d44c6a88, 0x2c2d54c6888,
   0x252d44c6a88, 0xc2364368681, 0xe0ec4ed888, 0x2a6a63143409, 0x86d64368681, 0x210ec4edc88, 0xc2364368681, 0x86364368681, 0xe0ec4ed888, 0x210ec4edc88, 0x262ec4c5c88, 0x86ae4370681,
   0xead44c5888, 0x21cd44c6a88, 0x252d44c6a88, 0x62d44c5888, 0x252d44c6a88, 0x21cd44c6a88, 0x252d44c6a88, 0x252d44c6a88, 0x2ad863183409, 0x8670c368681, 0x211ac4ebc88, 0x18270c368681,
   0xe0ec4ed888, 0x210ec4edc88, 0x262ec4c5c88, 0x84acc370681, 0xead44c5888, 0x21cd44c6a88, 0x21cd44c6a88, 0x84acc370681, 0x84acc370681, 0xeb544c3888, 0x190acc344681, 0x21d544c3a88,
   0x21d544c3a88, 0x233544c6a88, 0x62d44c5888, 0x252d44c6a88, 0x21cd44c6a88, 0x21cd44c6a88, 0x252d44c6a88, 0x252d44c6a88, 0x18270c368681, 0x8670c368681, 0xcd634c3a88, 0x311634e3a88,
   0x343634c3a88, 0x43a34c3a88, 0xcda34c3a88, 0x291a34e3c88, 0x2c3a34c3c88, 0x2c3a34c3c88, 0xc2d4c368681, 0x84d4c368681, 0xcd634c3a88, 0xa8d4c384681, 0x311634e3a88, 0x311634e3a88,
   0x343634c3a88, 0x18274c368681, 0x8474c368681, 0x8474c368681, 0xcd634c3a88, 0x311634e3a88, 0x311634e3a88, 0x43a34c3a88, 0x2c3a34c3c88, 0xcda34c3a88, 0x291a34e3c88, 0x291a34e3c88,
   0x2c3a34c3c88, 0x2c3a34c3c88, 0x53134c3888, 0xeb134c3888, 0x29d134c3888, 0x29d134c3888, 0x353134c3888, 0x2e3134c3888, 0x53134c3888, 0x2e3134c3888, 0xeb134c3888, 0x29d134c3888,
   0x29d134c3888, 0x2e3134c3888, 0x2e3134c3888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_32 : checkChunk 1 32 2
  [0x1d5e9538d0049, 0x394a43943409, 0x3c62aabb10049, 0x589943903409, 0x589943903409, 0x689945903409, 0xb5305660681, 0xc63b53710049, 0x589943903409, 0x55705660681, 0x15318c1b888, 0xa89943903409,
   0x689945903409, 0xb5305660681, 0xd6306a60681, 0x21c98a1ba88, 0xea306a60681, 0x25298c1ba88, 0x2c298c1b888, 0xc5cb538d0049, 0x474343943409, 0x558c3868681, 0x152e0c1c688, 0xc54343943409,
   0x474343943409, 0xb52c3860681, 0x1162c3a68681, 0x19ca0a1ca88, 0x12a2c3a70681, 0x1d2a0c1ca88, 0x1c2a0a1ea88, 0xc54343943409, 0x654345943409, 0x8486e668681, 0x6b4345943409, 0xd5846868681,
   0xd5846868681, 0x21ad041d688, 0xea846a44681, 0x342d041d688, 0x2c2d041e688, 0xa53343903409, 0x473343903409, 0xb4645660681, 0x8b3343943409, 0x154646660681, 0x115646668681, 0x19b1041d888,
   0x162646644681, 0x1d31041e888, 0x1e31041d888, 0x194645660681, 0xb4645660681, 0x115646668681, 0xd8d041c688, 0x115646668681, 0x115646668681, 0x21ad041d688, 0x21ad041d688, 0x21ad041d688,
   0x162646644681, 0x162646644681, 0x342d041d688, 0x2c2d041e688, 0x2c2d041e688, 0x2c2d041e688, 0x2c2d041e688, 0x5ab843903409, 0x353843903409, 0x5ab843903409, 0x72165660681, 0x394a43943409,
   0x5acc43943409, 0x42ba6660681, 0x5ab843903409, 0x5ab843903409, 0x42765660681, 0x86365660681, 0xc2365860681, 0x86365660681, 0x8caca1c688, 0x5ab843903409, 0x42765660681, 0xc2365860681,
   0x86365660681, 0x8a9c81b888, 0x43465d943409, 0x42ae3860681, 0x852e3860681, 0x852e3860681, 0x8caca1c688, 0xc2a66860681, 0x85a66660681, 0x8ad441c688, 0x85665660681, 0x85665660681,
   0x8b5441c688, 0x202d441d688, 0x8ad441c688, 0x8ad441c688, 0x40996b903409, 0x60996e903409, 0xb4344668681, 0xb42c4a68681, 0xb4644668681, 0x154644670681, 0xe8d081d688, 0x42b86b903409,
   0x42764668681, 0xc23a4a68681, 0x86364668681, 0x8cac81d688, 0x42b86b903409, 0x42764668681, 0xc2364c68681, 0x86364668681, 0x8a9c81b888, 0x862e4a68681, 0x8cac81d688, 0x85664668681,
   0x8b5481e688, 0x8ad481d688, 0x8ad481d688, 0x72704668681, 0xf2304a68681, 0xcb5841b888, 0x54ac4a70681, 0xb42c4a68681, 0xeae041c688, 0x61436e983409, 0x85a64670681, 0x43336b903409,
   0xb4644668681, 0xb4644668681, 0x154644670681, 0xeae041c688, 0xd4a44a70681, 0xd8d041c688, 0xb4644668681, 0xe91041d688, 0x262d041d688, 0xd8d041c688, 0x214a6b983409, 0x42d2c668681,
   0x42b86b903409, 0x4272c668681, 0x8632c668681, 0xc232ca68681, 0x8ad441c688, 0x4272c668681, 0xc232ca68681, 0x8b5c41b888, 0x42ceca68681, 0x842eca68681, 0x8cec41c688, 0xc2c6ca68681,
   0x8ad441c688, 0x8466c668681, 0x8b5441c688, 0x202d441d688, 0x8ad441c688, 0xc2c6ca68681, 0x42d2c668681, 0x88d541c688, 0x8466c668681, 0x4272c668681, 0x891541d688, 0x202d541d688,
   0x88d541c688, 0x88d541c688, 0x4272c668681, 0x8d1d41b888, 0x8d1d41b888, 0x8d1d41b888, 0x42ceca68681, 0x8ce541c688, 0x282e541c688, 0x8ce541c688, 0xc2c6ca68681, 0x84c6c668681,
   0x8ce541c688, 0x8466c668681, 0x8466c668681, 0x8da541c688, 0x282e541c688, 0x8ce541c688, 0x8ce541c688, 0x88d541c688, 0x88d541c688, 0x1831541d888, 0x891541d688, 0x55ac3860681,
   0x190ac11cc88, 0x6b4345943409, 0xd5a46860681, 0xd5a46860681, 0x31ad011c688, 0x156646860681, 0x19d1011ea88, 0x156646860681, 0x31ad011c688, 0x29cd011c688, 0x394645943409, 0x43465d943409,
   0x42ae3860681, 0x573845903409, 0x42765860681, 0xc2365860681, 0x852e3860681, 0xea8411c688, 0x42ce5860681, 0xd0ec51c688, 0xc2c65860681, 0xd0d451c688, 0xe15451c688, 0xd0d451c688,
   0x42ced860681, 0xe0f551c688, 0xe0f551c688, 0xc2c6d860681, 0x86c6d860681, 0xe0f551c688, 0x8666d860681, 0xe13551d688, 0xe0f551c688, 0xe0f551c688, 0xe0d551c688, 0xe0d551c688,
   0xe11551d688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_34 : checkChunk 1 34 2
  [0x56745860681, 0x31b1809b888, 0xd6345860681, 0x31b1809b888, 0xd6345860681, 0x21c9809ba88, 0x21c9809ba88, 0x558c3868681, 0x31ae009c688, 0x1562c3860681, 0x19d6009ca88, 0x1562c3860681,
   0x19ca009ca88, 0x19ca009ca88, 0xd5846868681, 0x31b1809b888, 0xd5846868681, 0x31b1809b888, 0x29d1809b888, 0x156646860681, 0x31b1809b888, 0x156646860681, 0x31b1809b888, 0x29d1809b888,
   0x195a43860681, 0xd5a46860681, 0x31b1809b888, 0x29d1809b888, 0x29d1809b888, 0x21c9809ba88, 0x21c9809ba88, 0x21c9809ba88, 0x21c9809ba88, 0x394645943409, 0x428eb868681, 0x573845903409,
   0x427ad860681, 0x862eb860681, 0xc23ad860681, 0xea8409c688, 0xc286e868681, 0x428eb868681, 0xe8c509c688, 0x8666d860681, 0x427ad860681, 0xe90509d688, 0x862eb860681, 0xc23ad860681,
   0x862eb860681, 0xe90509d688, 0x1c28509d888, 0xe88509c688, 0xe88509c688, 0x427ad860681, 0xc23ad860681, 0xd09c89b888, 0xe0ac89d688, 0xe15c89b888, 0xd09c89b888, 0x427ad860681,
   0x8d9d89b888, 0xc23ad860681, 0xa03ad845681, 0x8d9d89b888, 0xe09d89b888, 0xe09d89b888, 0x862ed860681, 0x8da589d688, 0xe0a589d688, 0x8d9d89b888, 0x8d9d89b888, 0x8d9d89b888,
   0x8b9ca9b888, 0xe09ca9b888, 0xe0eca9c688, 0x190aca9e888, 0x14286b870681, 0x8b9ca9b888, 0x8686b868681, 0x8b9ca9b888, 0x2109ca9ba88, 0xe09ca9b888, 0x8b9ca9b888, 0x2119ca9ba88,
   0x8b1ea9b888, 0x1423ab860681, 0x8b1ea9b888, 0xc09ea9b888, 0x8ae6a9c688, 0x862eb860681, 0x892ea9e688, 0x190a6a9ca88, 0x8b1ea9b888, 0x3111ea9b888, 0x3111ea9b888, 0x8b1ea9b888,
   0x8b9ca9b888, 0x8b9ca9b888, 0x8b9ca9b888, 0xe0eca9c688, 0x191aca9cc88, 0x8daca9c688, 0x8b9ca9b888, 0x8b9ca9b888, 0x2119ca9ba88, 0x8b9ca9b888, 0x2119ca9ba88, 0x8b9ca9b888,
   0x8b9ca9b888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_36 : checkChunk 1 36 2
  [0x65632c103409, 0x86a61960681, 0x311634e3a88, 0xeb634c3c88, 0x172641960681, 0xcd634c3a88, 0x65632c103409, 0x86d49960681, 0x311634e3a88, 0xeb634c3c88, 0x191741960681, 0xcd634c3a88,
   0xf2a41960681, 0xeb134c3888, 0x31b134c3888, 0x353134c3888, 0x353134c3888, 0x53134c3888, 0x65636c103409, 0x86d49960681, 0x211ac4ebc88, 0x182749960681, 0xddac4c3888, 0x182ac9960681,
   0xeb544c3888, 0x21d544c3a88, 0x53944c3888, 0x2ae66c103409, 0x86a61960681, 0x211ac4ebc88, 0x142661960681, 0xddac4c3888, 0xc2a61960681, 0xeb544c3888, 0x21d544c3a88, 0x53944c3888,
   0x182ac9960681, 0x86ac9960681, 0xcd634c3a88, 0x311634e3a88, 0x43a34c3a88, 0xcda34c3a88, 0xc2d49960681, 0x86d49960681, 0xcd634c3a88, 0x311634e3a88, 0x43a34c3a88, 0xcda34c3a88,
   0x53134c3888, 0xeb134c3888, 0x29d134c3888, 0xc8996b103409, 0xb5305320681, 0x3109cb1ba88, 0xea9cb03c88, 0xf2305320681, 0xcd93b03a88, 0xcd93b03a88, 0xc795b03a88, 0x2ae86b103409,
   0x8632d320681, 0x3109db1ba88, 0xc232d320681, 0xc795b03a88, 0xc795b03a88, 0x18270d320681, 0x8570d320681, 0xe09cb1ba88, 0x3109cb1ba88, 0x1794b03a88, 0x8d94b1ba88, 0x3109cb1ba88,
   0xf2305320681, 0xcd5851ba88, 0x46e32b103409, 0x8dd05320681, 0xd72e503c88, 0xf2305320681, 0xb5305320681, 0xd7ac503c88, 0x31754943888, 0x31754943888, 0x8dcc5320681, 0xdd13503a88,
   0x31715503a88, 0x35313503a88, 0x5313503a88, 0x2e313503c88, 0x29715503c88, 0x35313503a88, 0x35313503a88, 0xc232d320681, 0xcd9d503a88, 0x2ae86b103409, 0x86d2d320681, 0xe735503a88,
   0xc232d320681, 0x8632d320681, 0xc795b03a88, 0x31754943888, 0x86ced320681, 0xe715503a88, 0x31715503a88, 0x6315503a88, 0x2e315503c88, 0x29715503c88, 0x18270d320681, 0xe15c51ba88,
   0x85ccd320681, 0xe754503a88, 0x31754503a88, 0x5394503a88, 0x29794503c88, 0x29794503c88, 0x532b503c88, 0xe12b52bc88, 0xc2d0d320681, 0x85d0d320681, 0xe12b52bc88, 0xe12b52bc88,
   0x532b503c88, 0x31113b33a88, 0xe12b52bc88, 0x5313503a88, 0xdd13503a88, 0x2911352bc88] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_38 : checkChunk 1 38 2
  [0x689d2c103409, 0x8dd05320681, 0x31b5c883888, 0x3195e883a88, 0xf2305320681, 0xea9c883888, 0x31a9c883888, 0x3529c883888, 0x3529c883888, 0x65632c103409, 0x8dcc5320681, 0x31766883a88,
   0x1952c5320681, 0xdca3883a88, 0x316a5883a88, 0x352a3883a88, 0x8dcc5320681, 0xeb5c883888, 0x31b5c883888, 0x3195e883a88, 0x529c883888, 0x689d6c103409, 0x85d0d320681, 0x31b5c883888,
   0x18270d320681, 0xea9c883888, 0x31a9c883888, 0x85ccd320681, 0xeb5c883888, 0x31b5c883888, 0x529c883888, 0xc23a53a0681, 0xea9c883888, 0x1822e53a0681, 0xd6ac883888, 0x529c883888,
   0xc2d0d320681, 0x85d0d320681, 0xddab883888, 0xeb73883888, 0x52ab883888, 0xdcab883888, 0x310ab8ab888, 0x85ccd320681, 0x85ccd320681, 0xe1638aba88, 0x311638aba88, 0x52a3883a88,
   0xdca3883a88, 0x290a38abc88, 0x6363883a88, 0xe1638aba88, 0x311638aba88, 0x18ab03320681, 0xeb18a9b888, 0x629ca83888, 0x18aac3320681, 0xcda3a83a88, 0xcda3a83a88, 0xc7a5a83a88,
   0x18aac3320681, 0x8dac3320681, 0xcda3a83a88, 0x3172ea83888, 0x3172ea83888, 0x42a3a83a88, 0x342a3a83a88, 0x316a5a83a88, 0x342a3a83a88, 0x342a3a83a88, 0x8ed43320681, 0xeb18a9b888,
   0x31b1ea83888, 0x3191da83a88, 0x8ed43320681, 0x8ed43320681, 0xeb18a9b888, 0x31b1ea83888, 0x3191da83a88, 0x629ca83888, 0x2629ca83a88, 0x21c9ca83a88, 0x3429da83888, 0x3429da83888,
   0x631da83888, 0x631da83888, 0x31b1ea83888, 0x31b1ea83888, 0x3191da83a88, 0x21d9ca83a88, 0x182b0b320681, 0x8b9ca9b888, 0x629ca83888, 0x86d4b320681, 0x8b9ca9b888, 0x21d9ca83a88,
   0x86d4b320681, 0x86d4b320681, 0x8b9ca9b888, 0x21d9ca83a88, 0x629ca83888, 0x2629ca83a88, 0x21c9ca83a88, 0x1b9ca83888, 0x1b9ca83888, 0x21d9ca83a88, 0x21d9ca83a88, 0x629ca83888,
   0x182ae3360681, 0x8daca9b888, 0x62aca83888, 0x262aca83c88, 0x86d63360681, 0x8b9ca9b888, 0x629ca83888, 0x2629ca83a88, 0x1b9ca83888, 0x182b0b320681, 0xcda3a83a88, 0x42a3a83a88,
   0x182acb320681, 0xcda3a83a88, 0xcda3a83a88, 0x182acb320681, 0x85acb320681, 0xcda3a83a88, 0x3112baa3888, 0x42a3a83a88, 0x342a3a83a88, 0x310a3aa3a88, 0x43a3a83a88, 0x43a3a83a88,
   0x31b1ea83888, 0x31b1ea83888, 0x43a3a83a88, 0xcda3a83a88, 0x43a3a83a88, 0xcda3a83a88, 0xcda3a83a88, 0x43a3a83a88, 0x3112baa3888, 0xcda3a83a88, 0x6333a83888, 0xeb33a83888,
   0xeb33a83888, 0x6333a83888, 0x21d9ca83a88, 0xeb33a83888, 0xb5305660681, 0xb52c5860681, 0x8b93a23888, 0x86365660681, 0x8c9da23888, 0x853a5660681, 0x8c9da23888, 0x852e5860681,
   0x86b5a23888, 0x8715a23888, 0xeb58423888, 0x55cc5860681, 0xb52c5860681, 0xd7a8423888, 0x85c65660681, 0xb4645660681, 0xe760423a88, 0xd710423888, 0x2e310423888, 0x42d65660681,
   0x86365660681, 0x8795423888, 0x8d9d423888, 0x42ce5860681, 0x852e5860681, 0x86aea23888, 0x8715423888, 0x28315423888, 0x42d2d660681, 0x8b13423888, 0x28313423888, 0x8b13423888,
   0x8da3423a88, 0x42ced860681, 0x8d2b423888, 0x3032b423888, 0x8d2b423888, 0x84c6d660681, 0x8d63423a88, 0x283a3423c88, 0x8da3423a88, 0x8b13423888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_40 : checkChunk 1 40 2
  [0x42ce5860681, 0x210aeae3c88, 0xe1154e3888, 0x42ced860681, 0xd12b4e3888, 0xd12b4e3888, 0x86c6d860681, 0xe1634e3a88, 0xd1a34e3a88, 0xd1134e3888, 0xe09daa3888, 0xe0b5aa3888,
   0xb03ad865681, 0x8da3aa3a88, 0xe0a3aa3a88, 0x862ed860681, 0xe12baa3888, 0xe0abaa3888, 0x8da3aa3a88, 0xe135aa3888, 0x210b5aa3a88, 0xe11daa3888, 0x2109daa3a88, 0x8da3aa3a88,
   0xe12baa3888, 0x862eb860681, 0xe12baa3888, 0x210abaa3c88, 0x3111eaa3888, 0x8da3aa3a88, 0xe12baa3888, 0x3112baa3888, 0xe12baa3888, 0xe133aa3888, 0x3111eaa3888, 0xe133aa3888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_42 : checkChunk 1 42 2
  [0x55d05660681, 0xb5305660681, 0xea98a23888, 0x85c65660681, 0xb4645660681, 0xe6a0a23a88, 0x8b93a23888, 0x8b93a23888, 0xe710a23888, 0x42d2d660681, 0x8632d660681, 0x8c9da23888,
   0x42d2d660681, 0x8632d660681, 0x8c9da23888, 0x8795a23888, 0x8795a23888, 0x8715a23888, 0x42d2d660681, 0x8caba23888, 0x8caba23888, 0x8caba23888, 0x42d2d660681, 0x8ca3a23a88,
   0x8ca3a23a88, 0x8ca3a23a88, 0x84c6d660681, 0x8ca3a23a88, 0x8ca3a23a88, 0x8ca3a23a88, 0x8b13a23888, 0x8b93a23888, 0xeb58423888, 0xeb18423888, 0xb5a43860681, 0xe760423a88,
   0xb5a43860681, 0xe760423a88, 0x297a0423c88, 0xd7a0423a88, 0xd710423888, 0x2e310423888, 0xb5a43860681, 0xeb18423888, 0xb5a43860681, 0xeb58423888, 0x2e318423888, 0xeb18423888,
   0xd710423888, 0x26350423a88, 0x86c6b860681, 0x8715423888, 0x86c6b860681, 0x8795423888, 0x28315423888, 0x8715423888, 0x8d9d423888, 0x8d1d423888, 0x8715423888, 0x28315423888,
   0x86c6b860681, 0x8d1d423888, 0x86c6b860681, 0x8d9d423888, 0x2831d423888, 0x8d1d423888, 0x8715423888, 0x20395423a88, 0x86c6b860681, 0x8b13423888, 0x86c6b860681, 0x8b53423888,
   0x28313423888, 0x8b13423888, 0x8d63423a88, 0x8da3423a88, 0x86c6b860681, 0x8d63423a88, 0x86c6b860681, 0x8d63423a88, 0x283a3423c88, 0x8da3423a88, 0x8b13423888, 0x28313423888,
   0x8b13423888, 0x20353423a88, 0x8b13423888, 0x8b13423888, 0x20353423a88, 0x8b53423888, 0x8d63423a88, 0x8d63423a88, 0x8d63423a88, 0x30363423a88, 0x8d63423a88, 0x8b13423888,
   0x8d2b423888, 0x8d2b423888, 0x203ab423c88, 0x8dab423888, 0xe1154e3888, 0x86c6b860681, 0xe1354e3888, 0x8d95ae3888, 0xe1354e3888, 0xe1154e3888, 0x86c6b860681, 0xe1634e3a88,
   0xe1634e3a88, 0xd1a34e3a88, 0xd1134e3888, 0xd1134e3888, 0xe1634e3a88, 0xe1634e3a88, 0xe1634e3a88, 0xd1134e3888, 0xd12b4e3888, 0xd12b4e3888, 0xd1ab4e3888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_44 : checkChunk 1 44 2
  [0x42d2d660681, 0x8632d660681, 0xd09ed63888, 0x8756d63888, 0x8756d63888, 0xd116d63888, 0x42d2d660681, 0xd0a3d63c88, 0xd0a3d63c88, 0xd0a3d63c88, 0xd113d63888, 0x8d53d63888,
   0x2115e563c88, 0xd11e563888, 0xd116563888, 0x31116563888, 0x84c6d660681, 0xd11e563888, 0x84c6d660681, 0x2115e563c88, 0x3111e563888, 0xd11e563888, 0xd116563888, 0x21156563c88,
   0xe163563c88, 0xd1a3563c88, 0xd113563888, 0x31113563888, 0xd113563888, 0x21153563c88, 0xe163563c88, 0xd113563888, 0xd133563888, 0xd133563888, 0x2115e563c88, 0xe173563888,
   0xe09daa3888, 0x8632d660681, 0x8d9daa3888, 0xe09daa3888, 0x8d95ae3888, 0x8d9daa3888, 0xe0a3aa3a88, 0xe0a3aa3a88, 0xe0a3aa3a88, 0xe0a3aa3a88, 0xe0a3aa3a88, 0x8da3aa3a88,
   0x8da3aa3a88, 0xe0a3aa3a88, 0x8da3aa3a88, 0x8da3aa3a88, 0x8dabaa3888, 0x8b5eca3888, 0x211954e3a88, 0x8d1dca3888, 0x2109dca3a88, 0x2115eca3a88, 0x8b5eca3888, 0x8d63ca3a88,
   0x290a3ca3c88, 0x8d63ca3a88, 0x290a3ca3c88, 0x8d63ca3a88, 0x8d63ca3a88, 0x290a3ca3c88, 0x21173ca3a88, 0x8d63ca3a88, 0x21173ca3a88] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_46 : checkChunk 1 46 2
  [0xd6224a44681, 0xae344644681, 0x21a83685688, 0xd0364c44681, 0xae344644681, 0x31aa3684688, 0x156644644681, 0x31b13705688, 0x21d53746688, 0x21d53746688, 0x72a0c744681, 0x21cac685688,
   0x21d54746688, 0x573a63023409, 0x7260c744681, 0xb074c344681, 0xea84684688, 0x19074c344681, 0x11dac704688, 0xa874c384681, 0x21cac685688, 0x310ac6ac688, 0x190acc344681, 0x21d54746688,
   0x31b54704688, 0x29d94704688, 0x29d94704688, 0xd6841b04681, 0x156841704681, 0x31883885688, 0x31aa3885688, 0xd6841b04681, 0x318d5945688, 0x156641704681, 0x318d5945688, 0x298d5986688,
   0x35465d023409, 0x57465d023409, 0xb1829704681, 0x310a589d688, 0xd0869b04681, 0x318d5945688, 0x150669704681, 0x318d5945688, 0x298d5986688, 0x57465d023409, 0xb5809704681, 0xb5609704681,
   0xb5609704681, 0xba84885688, 0x310ac89d688, 0x1508c9d04681, 0x31ad481d688, 0x29cd481e688, 0x29cd481e688, 0x29cd481e688, 0xae841704681, 0x21cc4545688, 0x156641704681, 0x31b03505688,
   0xae641704681, 0x21cc4545688, 0x21cc4545688, 0x31b6041c688, 0x31ae041c688, 0xa9941704681, 0x31ae041c688, 0x191741704681, 0x31b6041c688, 0xa9741704681, 0x31ae041c688, 0x29ce041c688,
   0x21cd4545688, 0x21cd4545688, 0x156641704681, 0x31b13505688, 0x29d13506688, 0x21cd4545688, 0x21cd4545688, 0xb5809704681, 0xb5609704681, 0xeac4504688, 0x21cec41d688, 0x21cec41d688,
   0x21cd4545688, 0x21cd4545688, 0xb1a21744681, 0x573a63023409, 0xb1621744681, 0xb1621744681, 0xeac4504688, 0x21dac41d688, 0x21cec41d688, 0x21cd4545688, 0x21cd4545688, 0x150661744681,
   0x21d54546688, 0x21d54546688, 0x21cd4545688, 0x21cd4545688, 0xb5809704681, 0xeb03505688, 0xb5609704681, 0xb5609704681, 0xeb03505688, 0x29d03506688, 0xeb03505688, 0x31b63424688,
   0x29da3424688, 0xa8949704681, 0x31b63424688, 0x31b63424688, 0x31b63424688, 0x31b63424688, 0x29da3424688, 0x29da3424688, 0x29d13506688, 0x29d13506688, 0x29d13506688, 0x29d13506688,
   0xd6841b04681, 0x31ad4b04688, 0x31ad4b04688, 0xd0869b04681, 0x31ad4b04688, 0x31ad4b04688, 0x1908c9b04681, 0x31ad4b04688, 0x31ad4b04688, 0x31ad4b04688, 0xa9981b04681, 0x310ec51c688,
   0x3112e51d688, 0x310ec51c688, 0x31ad4504688, 0x31ad4504688, 0x31b13505688, 0x310ec51c688, 0x31ad4504688, 0x31ad4504688, 0x31ad4504688, 0x31b54504688, 0xa8989b04681, 0xcdab505688,
   0xcdab505688, 0x3112b52d688, 0x3112b52d688, 0x31b53504688, 0x31b53504688, 0x29d13506688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_48 : checkChunk 1 48 2
  [0xd6344344681, 0x31b63684688, 0x8ed44344681, 0x31b63684688, 0x31aa3684688, 0x31aa3684688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0x21dac685688, 0x21cac685688,
   0x21dac685688, 0x21dac685688, 0x21cac685688, 0x21dac685688, 0x19074c344681, 0x31b63684688, 0x31b63684688, 0xa8d4c384681, 0x31b63684688, 0x31b63684688, 0x29ca3684688, 0x29ca3684688,
   0x31b63684688, 0x31b63684688, 0x31b63684688, 0x31b63684688, 0xbb66886688, 0x31aa3885688, 0x318ee885688, 0x318ee885688, 0x8d8c3304681, 0xbdac885688, 0x310acb1c688, 0x318ab885688,
   0x318ab885688, 0xbda5885688, 0x310a589d688, 0xe8f5885688, 0x318ee885688, 0x1508cb304681, 0xbdaca84688, 0x310acb1c688, 0x298b5886688, 0x298b5886688, 0x310ec89d688, 0x310ac89d688,
   0xbda5885688, 0x29ca3886688, 0x310e589d688, 0x310e589d688, 0x290b3d2c688, 0xbda5885688, 0x31b63684688, 0x31b63684688, 0x3192b685688, 0x3192b685688, 0x190373304681, 0x3192b685688,
   0x3192b685688, 0x8e943304681, 0x3192b685688, 0x3192b685688, 0x21cab685688, 0x21cab685688, 0x31b63684688, 0x31b63684688, 0x31b63684688, 0x31b63684688, 0x21dac685688, 0x21dac685688,
   0x21cac685688, 0x21b74686688, 0x21dac685688, 0x21dac685688, 0x21cac685688, 0x21b74686688, 0xcda5685688, 0xcda5685688, 0x29da5684688, 0x29da5684688, 0x29da5684688, 0x29da5684688,
   0x31b63684688, 0x31b63684688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0x3192b685688, 0xc6c6d48d0049, 0x589b20a23409, 0x56744644681, 0x16360624688,
   0x689b20a23409, 0xae344644681, 0x31aa0624688, 0x352a0624688, 0xa53320a23409, 0xb5644644681, 0x156644644681, 0x21b50626688, 0x21b50626688, 0x1aa644644681, 0xeb50624688, 0x21b50626688,
   0x21d50626688, 0x583a63a23409, 0x6a624644681, 0xb5224644681, 0x8ca5624688, 0x583a63a23409, 0x50764644681, 0xa8364644681, 0x8ca5624688, 0xa8664644681, 0x8d95624688, 0x8d15625688,
   0x689b20a23409, 0x6a744644681, 0x31b60424688, 0x33360424688, 0x1aa344644681, 0xeae0424688, 0x655320a23409, 0xb5a44644681, 0x31ae0424688, 0xa53320a23409, 0x473320a23409, 0xb5644644681,
   0x156644644681, 0x31b60424688, 0x33360424688, 0x1aa644644681, 0xb5644644681, 0xeae0424688, 0x29ce0424688, 0x2e2e0424688, 0x195a44644681, 0xead0424688, 0x21ad0425688, 0x252d0426688,
   0x1aa644644681, 0xb5644644681, 0xbb50424688, 0x156644644681, 0x21b50426688, 0x21b50426688, 0x1aa644644681, 0x23350426688, 0x23350426688, 0x23350426688, 0x352d0424688, 0x262d0425688,
   0x21ad0425688, 0x252d0426688, 0x252d0426688, 0x56c2c644681, 0x583a63a23409, 0x7262c644681, 0xb03ac644681, 0x8cd5424688, 0x507ac644681, 0x8ce5424688, 0x8cd5424688, 0xb066c644681,
   0x8d95424688, 0x202d5425688, 0x56c2c644681, 0x8b13425688, 0xb066c644681, 0x7262c644681, 0x8b53424688, 0x28313426688, 0x8b13425688, 0x507ac644681, 0x8b63424688, 0x8ba3424688,
   0x86c6c66c681, 0x8b63424688, 0xb066c644681, 0xb066c644681, 0x8b63424688, 0x283a3424688, 0x8ba3424688, 0x8b13425688, 0x20353426688, 0x8b53424688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_50 : checkChunk 1 50 2
  [0x568c3a44681, 0x56624a44681, 0x21c83165688, 0xd6846a44681, 0x21cd0165688, 0x190664a44681, 0x21d50166688, 0x21cd0165688, 0x190a63a44681, 0x210d5165688, 0x210d5165688, 0xa8c63a44681,
   0x210d5165688, 0x210d5165688, 0x190664a44681, 0x21195165688, 0x21195165688, 0x210d5165688, 0x568c3a44681, 0x21ce80a5688, 0xa8171ea23409, 0x56624a44681, 0x190664a44681, 0x21b700a6688,
   0x1902e3a44681, 0x31b030a5688, 0x1902e3a44681, 0x21ca80a5688, 0x21ca80a5688, 0x507a4a44681, 0x31b600a4688, 0x31b600a4688, 0x31aa00a4688, 0x21ce80a5688, 0x21ce80a5688, 0x190664a44681,
   0x21da80a5688, 0x190664a44681, 0x21da80a5688, 0x21da80a5688, 0x19086ba44681, 0x3112b0a5688, 0x3112b0a5688, 0x21ca80a5688, 0x21ca80a5688, 0x310a50a4688, 0xb1a50a4688, 0x190a63a44681,
   0x210b50a5688, 0x210b50a5688, 0x210f50a5688, 0x190664a44681, 0x21156166688, 0x21156166688, 0x210b50a5688, 0x509aba44681, 0x310a30a4688, 0x290a30a4688, 0x507aca44681, 0x311630a4688,
   0x311630a4688, 0x311630a4688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688, 0x311630a4688, 0x311630a4688, 0x311630a4688, 0x311630a4688, 0x311630a4688,
   0x311630a4688, 0x311630a4688, 0x311630a4688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_52 : checkChunk 1 52 2
  [0x689d68823409, 0x589d68823409, 0xae344644681, 0x190364644681, 0x11b60624688, 0x16360624688, 0x689d68823409, 0x6ad44644681, 0x6ad44644681, 0x31aa0624688, 0x352a0624688, 0x1aa344644681,
   0xae344644681, 0xeaa0624688, 0xae344644681, 0x31aa0624688, 0x29ca0624688, 0x1aa344644681, 0x352a0624688, 0x2e2a0624688, 0x352a0624688, 0xc53368823409, 0xae344644681, 0x31b10625688,
   0x1aa344644681, 0xeb50624688, 0x21b50626688, 0x21d50626688, 0x1aa644644681, 0xb5644644681, 0xeb10625688, 0x156644644681, 0x31b10625688, 0x29d10626688, 0x29d10626688, 0x195a44644681,
   0xeb50624688, 0x21b50626688, 0x21b50626688, 0x31b10625688, 0xeb10625688, 0x29d10626688, 0x29d10626688, 0x29d10626688, 0x29d10626688, 0x56c2c644681, 0xb03ac644681, 0x8ca5624688,
   0x509ad644681, 0xb03ac644681, 0x8ca5624688, 0x8d95624688, 0x8d95624688, 0x8d15625688, 0xb03ac644681, 0xb03ac644681, 0x8b13625688, 0x56c2c644681, 0x8aa3624688, 0x8aa3624688,
   0x8aa3624688, 0xb03ac644681, 0xb03ac644681, 0x8b63624688, 0x509ad644681, 0x8aa3624688, 0x8aa3624688, 0x8aa3624688, 0xb03ac644681, 0x8b13625688, 0x8b13625688, 0x8b13625688,
   0x8b13625688, 0x8b53624688, 0xc89b98823409, 0x6a943c44681, 0x31aa0a24688, 0xa8363c44681, 0xa8363c44681, 0xbaa0a24688, 0x31aa0a24688, 0x332a0a24688, 0xa54358823409, 0x6a943c44681,
   0x21ad0a26688, 0xa8363c44681, 0xa8363c44681, 0xead0a24688, 0x21ad0a26688, 0x21ad0a26688, 0x1aa843a44681, 0xae843a44681, 0xead0a24688, 0x15086bc44681, 0x21ad0a26688, 0x31ad0a24688,
   0xbd10a26688, 0x1aa843a44681, 0xae843a44681, 0xbb90a24688, 0x15086bc44681, 0xbb90a24688, 0x21ca8a26688, 0x232a8a26688, 0x31ad0a24688, 0x21ad0a26688, 0xead0a24688, 0x21ad0a26688,
   0x31ad0a24688, 0x21cd0a26688, 0xbd10a26688, 0x354658823409, 0x7282ba44681, 0x5ad658823409, 0x7282ba44681, 0xa622ba44681, 0xa622ba44681, 0x8aa6a24688, 0x509aba44681, 0xa03aba44681,
   0x8aa6a24688, 0x509aba44681, 0xa03aba44681, 0x8ad6a24688, 0xb086ba44681, 0x8ad6a24688, 0xb086ba44681, 0xb0aeaa4688, 0x202d6a26688, 0x8ad6a24688, 0xb086ba44681, 0x7282ba44681,
   0x8b13a26688, 0xb086ba44681, 0x7282ba44681, 0x8aa3a24688, 0x202aba26688, 0x8aa3a24688, 0x8aa3a24688, 0x509aba44681, 0x8aa3a24688, 0x8aa3a24688, 0x8aa3a24688, 0x509aba44681,
   0x8b13a26688, 0x202aba26688, 0x8b13a26688, 0x8b13a26688, 0x8b13a26688, 0x302a3a24688, 0x8b93a24688, 0xa8363c44681, 0xa8363c44681, 0xbb60424688, 0x31b60424688, 0x33360424688,
   0x6a943c44681, 0xbb60424688, 0x31b60424688, 0x31b60424688, 0x352e0424688, 0xeae0424688, 0x29ce0424688, 0x352e0424688, 0x352e0424688, 0x6a943c44681, 0xead0424688, 0x21ad0425688,
   0x252d0426688, 0xa8363c44681, 0xa8363c44681, 0xbb10425688, 0x29d10426688, 0x2b310426688, 0x352d0424688, 0x262d0425688, 0x21ad0425688, 0x252d0426688, 0x252d0426688, 0x1aa843a44681,
   0xae843a44681, 0xdce8424688, 0xae843a44681, 0x21ce8425688, 0xbd28425688, 0x352e8424688, 0x1a2a43a44681, 0xa6a43a44681, 0xa6a43a44681, 0xbd28425688, 0x33328425688, 0xbd28425688,
   0x1aa843a44681, 0xae843a44681, 0xbda8424688, 0xae843a44681, 0x21da8425688, 0x21da8425688, 0x21da8425688, 0x352e8424688, 0x262e8425688, 0xdce8424688, 0x21ce8425688, 0xdce8424688,
   0x252e8426688, 0x352e8424688, 0x352d0424688, 0xead0424688, 0x29cd0424688, 0x29cd0424688, 0x352d0424688, 0x2e2d0424688, 0x33310425688, 0x2b310426688, 0xbb10425688, 0x29d10426688,
   0x29d10426688, 0x2b310426688, 0x2b310426688, 0x33350424688, 0x23350426688, 0x21b50426688, 0x21b50426688, 0x21b50426688, 0x23350426688, 0xb086ba44681, 0x8cd5424688, 0xb086ba44681,
   0x8d95424688, 0x202d5425688, 0x8cd5424688, 0x8da5424688, 0x8ce5424688, 0x8cd5424688, 0x202d5425688, 0xb086ba44681, 0xe0f5564688, 0xb086ba44681, 0x8d95624688, 0x202f5425688,
   0xe0f5564688, 0x8cd5424688, 0x20395425688, 0xb086ba44681, 0x8b13425688, 0xa622ba44681, 0xa622ba44681, 0x8b13425688, 0xb086ba44681, 0x8b53424688, 0x28313426688, 0x8b13425688,
   0xa03aba44681, 0x8b63424688, 0x8b63424688, 0x8ba3424688, 0x8b13425688, 0xa03aba44681, 0x8b13425688, 0x28313426688, 0x8b13425688, 0x28313426688, 0x8b13425688, 0x20353426688,
   0x8b13425688, 0x8b13425688, 0x28313426688, 0x8b13425688, 0x8b13425688, 0x20353426688, 0x8b53424688, 0x8b63424688, 0x8b63424688, 0x8b63424688, 0x8b13425688, 0x28313426688,
   0x8b13425688, 0x8d2b425688, 0x8d2b425688, 0x3032b425688, 0x8d2b425688, 0x8d2b425688, 0x203ab425688, 0x8dab424688, 0x44435d823409, 0x6a8c3a44681, 0x19086ba44681, 0x11ce0164688,
   0x1902e3a44681, 0x11d03165688, 0x6a8c3a44681, 0x21c83165688, 0xae2c3a44681, 0x21c83165688, 0x310a3164688, 0x6a983a44681, 0x21cd0165688, 0x31113165688, 0x21cd0165688, 0xae843a44681,
   0x21cd0165688, 0x19086ba44681, 0x21cd0165688, 0x310d5164688, 0x190664a44681, 0x31113165688, 0x31113165688, 0x21d50166688, 0x21d50166688, 0x310d5164688, 0x310d5164688, 0x210d5165688,
   0x210d5165688, 0x19086ba44681, 0x210d5165688, 0x310d5164688, 0x19086ba44681, 0x210d5165688, 0x310d5164688, 0x21195165688, 0x310d5164688, 0x709aba44681, 0x21193165688, 0x31153164688,
   0x709aba44681, 0x31113165688, 0x31113165688, 0x31113165688, 0x31113165688, 0x31153164688, 0x31153164688, 0x31153164688, 0x31153164688, 0x31113165688, 0x31113165688, 0x31113165688,
   0x31113165688, 0x31113165688, 0x31113165688, 0x31153164688, 0x31153164688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_54 : checkChunk 1 54 2
  [0xae846644681, 0x21ce80a5688, 0x156846644681, 0x21ce80a5688, 0x29ce00a4688, 0x156224644681, 0x156224644681, 0x31b030a5688, 0x29d030a6688, 0x29d030a6688, 0xae846644681, 0x21ca80a5688,
   0x156846644681, 0x21ca80a5688, 0x21ca80a5688, 0xae344644681, 0xae344644681, 0x21ce80a5688, 0x21ce80a5688, 0x29ce00a4688, 0x21ca80a5688, 0x29ca00a4688, 0x21ca80a5688, 0x29ca00a4688,
   0x190364644681, 0x31b600a4688, 0x31b600a4688, 0x31aa00a4688, 0x31aa00a4688, 0xae344644681, 0x31ae00a4688, 0x29ce00a4688, 0x29ca00a4688, 0x29ca00a4688, 0x21ce80a5688, 0x21ce80a5688,
   0x190364644681, 0x3112b0a5688, 0x3112b0a5688, 0xae344644681, 0x21ce80a5688, 0x21ce80a5688, 0x21ca80a5688, 0x21ca80a5688, 0x29ce00a4688, 0x29ce00a4688, 0x29ce00a4688, 0x31b600a4688,
   0x31b600a4688, 0x31b600a4688, 0x31b600a4688, 0x29ca00a4688, 0x29ca00a4688, 0x29ca00a4688, 0x29ce00a4688, 0x29ce00a4688, 0x29ce00a4688, 0x29ce00a4688, 0x1503ac644681, 0x310a50a4688,
   0x290a50a4688, 0x310a50a4688, 0x290e50a4688, 0x290a50a4688, 0x1503ac644681, 0x210b50a5688, 0x210b50a5688, 0x210f50a5688, 0x210f50a5688, 0x210b50a5688, 0x290a50a4688, 0x290a50a4688,
   0x290a50a4688, 0x290a50a4688, 0x290e50a4688, 0x290e50a4688, 0x290a50a4688, 0x290a50a4688, 0x290e50a4688, 0x290e50a4688, 0xb03ac644681, 0x310a30a4688, 0x290a30a4688, 0x311630a4688,
   0x310a30a4688, 0x290a30a4688, 0xb03ac644681, 0x210ab0a5688, 0x210ab0a5688, 0x3112b0a5688, 0x3112b0a5688, 0x210ab0a5688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688,
   0x311630a4688, 0x311630a4688, 0x311630a4688, 0x311630a4688, 0x290a30a4688, 0x290a30a4688, 0x290a30a4688, 0x310a30a4688, 0x290a30a4688, 0x310a30a4688, 0x311630a4688, 0x311630a4688,
   0x310a30a4688, 0x310a30a4688, 0x311630a4688, 0x311630a4688, 0x210ab0a5688, 0x210ab0a5688, 0x210ab0a5688, 0x210ab0a5688, 0x3112b0a5688, 0x3112b0a5688, 0x3112b0a5688, 0x3112b0a5688,
   0x211ab0a5688, 0x211ab0a5688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_56 : checkChunk 1 56 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_58 : checkChunk 1 58 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_60 : checkChunk 1 60 2
  [0x86c63a6c681, 0x86c63a6c681, 0xe0f5564688, 0x310d5564688, 0xb195564688, 0x19086ba6c681, 0xa0c6ba6c681, 0xd193564688, 0xd193564688, 0x31153564688, 0xd193564688, 0x31153564688,
   0xd193764688, 0xe173564688, 0x283a66b63409, 0xd0364c6c681, 0xb0664c6c681, 0x290b56a4688, 0x50774c6c681, 0x290a36a4688, 0x311636a4688, 0x50d63c6c681, 0x290a56a4688, 0x85c63c6c681,
   0x85c63c6c681, 0x290b56a4688, 0x291a56a4688, 0x291a56a4688, 0xa0d4b36c681, 0x290a56a4688, 0x291a56a4688, 0x291a56a4688, 0x311636a4688, 0xd1ab6a4688, 0xd1ab6a4688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_62 : checkChunk 1 62 2
  [0x5076466c681, 0x19036466c681, 0x290a56a4688, 0x291a56a4688, 0x291a56a4688, 0x507ac66c681, 0x290a36a4688, 0x19066c66c681, 0x310ab6a4688, 0x311636a4688, 0x311636a4688, 0x311636a4688,
   0xd1ab6a4688, 0xd1ab6a4688, 0x291a56a4688, 0x291a56a4688, 0x291a56a4688, 0x291a56a4688, 0x291a56a4688, 0x311636a4688, 0xd1ab6a4688, 0xd1ab6a4688, 0x311636a4688, 0x311636a4688,
   0x311666a4688, 0x311666a4688, 0x8b73ca4688, 0x8b73ca4688, 0x8b73ca4688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_64 : checkChunk 1 64 2
  [0x284c5d963409, 0xa03aba6c681, 0x19086ba6c681, 0x290d4d2c688, 0x509aba6c681, 0x290b3d2c688, 0x8d53d2c688, 0x509aba6c681, 0x290d452c688, 0x19086ba6c681, 0x310ec52c688, 0x290d452c688,
   0x509aba6c681, 0xa03aba6c681, 0x2919352c688, 0x3115352c688, 0x3115352c688, 0x3115352c688, 0x3115352c688, 0x8dab52c688, 0x8dab52c688, 0xb03ac66c681, 0x310ac6ac688, 0xb03ac66c681,
   0x290b46ac688, 0xe1746ac688, 0xb03ac66c681, 0x290a36ac688, 0xb03ac66c681, 0x290b36ac688, 0x311636ac688, 0x311636ac688, 0x311636ac688, 0xe1736ac688, 0xe1736ac688, 0xa03ae66c681,
   0xb0accac688, 0x509ae66c681, 0xa03ae66c681, 0x290b4cac688, 0x290f4cac688, 0x290f4cac688, 0x290a3cac688, 0x509ae66c681, 0x290b3cac688, 0x8d63cac688, 0x8d63cac688, 0x8973cac688,
   0x8973cac688, 0x8dac6ac688, 0xe1746ac688, 0xe1746ac688, 0xe1746ac688, 0xe1746ac688, 0x311636ac688, 0xe1736ac688, 0xe1736ac688, 0x311636ac688, 0x311636ac688, 0x8dac6ac688,
   0x8dac6ac688, 0xe1746ac688, 0xe1746ac688, 0xe1746ac688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_66 : checkChunk 1 66 2
  [0x19086ba6c681, 0xa0c6ba6c681, 0x310d4b1c688, 0x508eba6c681, 0x310d4b1c688, 0x310d4b1c688, 0x8b94b1c688, 0x50ce3a6c681, 0x310d5b1c688, 0x310d5b1c688, 0x8d95b1c688, 0x310d4b1c688,
   0x8b94b1c688, 0x310d4b1c688, 0x290d451c688, 0x3115451c688, 0x290d451c688, 0x290f451c688, 0xe17451c688, 0x290d551c688, 0x2919551c688, 0x290f551c688, 0x8b56d1c688, 0x8b56d1c688,
   0x290d451c688, 0x3115451c688, 0x3115451c688, 0x290d451c688, 0x3115451c688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_68 : checkChunk 1 68 2
  [0x50774c6c681, 0xe0b4a9c688, 0x310aca9c688, 0xe0b4a9c688, 0xd0364c6c681, 0x50764c6c681, 0x310a5a9c688, 0xb02e4c6c681, 0xe0b5a9c688, 0x8da5a9c688, 0x310a5a9c688, 0x8b66c9c688,
   0xe0b4a9c688, 0x8daca9c688, 0xa0d4b36c681, 0x310aca9c688, 0x508ebc6c681, 0x310aca9c688, 0xe0f4a9c688, 0xe0b4a9c688, 0x50d63c6c681, 0x310a5a9c688, 0x50ce3c6c681, 0xe0b5a9c688,
   0x310e5a9c688, 0x310a5a9c688, 0x310aca9c688, 0x310eca9c688, 0xd0acc9c688, 0xd0ecc9c688, 0x290e5c9c688, 0x290a5c9c688, 0x8b66c9c688, 0x290a5c9c688, 0x290f5c9c688, 0x3115655c688,
   0x290e5c9c688, 0x8b66c9c688, 0x290a5c9c688, 0x8b74c9c688, 0xd0acc9c688, 0xd0ecc9c688, 0x8b74c9c688, 0xe0b4a9c688, 0xe0f4a9c688, 0x310aca9c688, 0x310eca9c688, 0x310eca9c688,
   0x8da5a9c688, 0x310a5a9c688, 0x310e5a9c688, 0x8d95b1c688, 0xe0f5a9c688, 0x8b66c9c688, 0xe0b4a9c688, 0x8daca9c688, 0x310aca9c688, 0x8daca9c688, 0x310aca9c688, 0x310eca9c688,
   0x310eca9c688, 0x310aca9c688, 0x310eca9c688, 0x310eca9c688, 0x310eca9c688, 0x310a5a9c688, 0x310e5a9c688, 0xe0f5a9c688, 0xe0f5a9c688, 0x310aca9c688, 0x310eca9c688, 0x310aca9c688,
   0x310eca9c688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_70 : checkChunk 1 70 2
  [0x45c3688e0409, 0x4c9968918409, 0x689b20760409, 0xd1c21aec081, 0x4c9968918409, 0x689b20760409, 0xd621ca6c081, 0x153224c5c081, 0x519bb0ae0409, 0x899d688e8409, 0x153224c5c081, 0x9922eb23081,
   0xd1224aec081, 0x1a2449458d0, 0x4f6368918409, 0x42b3a2ca1a049, 0x4f6368918409, 0x656320760409, 0x8d0658e3081, 0x9e86e86b081, 0xad4346998409, 0x9e86e86b081, 0xca86eaec081, 0x11d0dcc58d0,
   0xab876a5c081, 0x1170db03b10, 0x15a869d33081, 0xad4346998409, 0x15a869d33081, 0xca86eaec081, 0x1950dd458d0, 0x3350d305650, 0x15a869d33081, 0x3350d305650, 0x1950dd458d0, 0x6b4a70760409,
   0x6b4a70760409, 0x5580e8eb081, 0xad6846918409, 0x5a10eb23081, 0x6b6868728409, 0x6b6868728409, 0x5610eae3081, 0xd610d2e5081, 0xd610d2e5081, 0xac21ac4ad0, 0x3270d2e3081, 0x15670e2e3081,
   0x15670e2e3081, 0xe4e1ac4ad0, 0x162709cf3081, 0xc4e1ac6ad0, 0x15670e2e3081, 0x15670e2e3081, 0xace1ac4ad0, 0x2ace12c42d0, 0x2ace12c42d0, 0x15370e326081, 0xa6e1986b10, 0x2a6e1386310,
   0x162709cf3081, 0xc4e1ac6ad0, 0x1aa709ae3081, 0x1aa709ae3081, 0xd4e1cc4ad0, 0x2c4e12c62d0, 0x2c4e12c62d0, 0x2c4e12c62d0, 0x354e12c42d0, 0x354e12c42d0, 0x9e809b2b081, 0xd6809aec081,
   0x1ad03345850, 0x32705343850, 0xab809b1c081, 0x153809d1c081, 0x32705343850, 0x99829b2b081, 0xd1829aec081, 0x1a3053458d0, 0x13305305710, 0x1a3053458d0, 0x9e8c9b2c081, 0x1518e9cdc081,
   0x32b1821b850, 0x3291821ba50, 0x998e9b2c081, 0x1518e9cdc081, 0x3231d3458d0, 0x1331d306b10, 0x2a31d3868d0, 0x14ccd305650, 0x116661aeb081, 0x22ccc345650, 0x22ccc345650, 0x226cc386a50,
   0x146cd345850, 0x113669d35081, 0x226cc386a50, 0x226cc386a50, 0x344cd305650, 0x1626698f3081, 0x344cd305650, 0x2c4cd306650, 0x2c4cd306650, 0xaa4c58b98409, 0xb1819b2b081, 0x32a59b23081,
   0xd6a59b34081, 0x16b4b304650, 0x14b4b306650, 0xd6a59b34081, 0x1ad4b346850, 0x1ad4b346850, 0x1a94b384a50, 0x1c54b346850, 0xe2a59d74081, 0x1c54b346850, 0x1c54b346850, 0x1c54b346850,
   0x132609aeb081, 0xb56098e3081, 0x158c12c42d0, 0x22ac9adc081, 0x132ac9cdd081, 0xa6ac9adc081, 0x16b593042d0, 0x9eac9b34081, 0x13b59306310, 0x22d593462d0, 0x22d593462d0, 0x329593442d0,
   0x11aac9d35081, 0x23559346310, 0x23559346310, 0x23559346310, 0x23559346310, 0x65193052d0, 0x2ad193062d0, 0x16b193052d0, 0x13b19305310, 0x2ad193062d0, 0x2ad193062d0, 0x2a9193862d0,
   0x13919346350, 0x2a9193862d0, 0x2a9193862d0, 0x2b519306310, 0x35519303310, 0x35519303310, 0x4c9d43960409, 0x889cc38e8409, 0x8d6252e3081, 0x8b62e32c081, 0x162786344681, 0x10a6262eb081,
   0x214c4a46ad0, 0x9e22d323081, 0xb09cc3ae0409, 0x9e22d323081, 0xd52242ec081, 0x1aa43845850, 0xa323635c081, 0x22644a43a50, 0x15a22e323081, 0xb11cc3ae0409, 0x15a22e323081, 0x11a22e32b081,
   0x23444c45650, 0x23444c45650, 0x11a22e32b081, 0x23444c45650, 0x23444c45650, 0x9d10d323081, 0x8552c38e8409, 0x9d10d323081, 0x8b52c38e8409, 0x8e12d2e3081, 0xca12d2e5081, 0x11c25644ad0,
   0xa570e2eb081, 0xab42c38e0409, 0x8e72d2e3081, 0x14a72e2e3081, 0x11ce5a44ad0, 0x13c65a44650, 0x15a32e323081, 0x13c65a44650, 0xd632d2e5081, 0x1ac63a44a50, 0x1ac63a44a50, 0xb94c438e0409,
   0xb521b323081, 0xa611b36b081, 0xab3873103409, 0x8d11b323081, 0xca11d325081, 0x11a23645710, 0x14a63645650, 0xd631d325081, 0x1ac63a44a50, 0x1ac63a44a50, 0xb94c438e0409, 0x574a438e0409,
   0xb460d2e3081, 0x11560e2eb081, 0xb460d2e3081, 0x16ac18418d0, 0x9d0ce32c081, 0x13c19841b10, 0x11a0cd335081, 0x9d0ce32c081, 0x13c19841b10, 0x1160cd2dd081, 0x1160cd2dd081, 0x22c19641ad0,
   0x22c19641ad0, 0x22c19641ad0, 0x9d8ce32c081, 0x13d19a41b10, 0x1568ce2dc081, 0x1568ce2dc081, 0x32b196418d0, 0x2ad196418d0, 0x2ad196418d0, 0x13d19a41b10, 0x2b519c41d10, 0x13d19a41b10,
   0x2ad196418d0, 0x2ad196418d0, 0xac74c2f3081, 0x18a7642eb081, 0x11cec8458d0, 0x116ee845d10, 0x354e98418d0, 0x314ec8458d0, 0x13c6c845650, 0x19a36436b081, 0x13c6c845650, 0x1ac6b845850,
   0x1566c843850, 0x3346c845650, 0x19a36436b081, 0x3346c845650, 0x3346c845650, 0x3346c845650, 0x13b5c846850, 0x18aae42dc081, 0x11b5c8468d0, 0x3155e843b10, 0x1195e846ad0, 0x33559841b10,
   0x18aae42dc081, 0x3155e843b10, 0x3155e843b10, 0x3155e843b10, 0x2b45c846850, 0x2ac5c843850, 0x2b45c846850, 0x3545c843850, 0x2b45c846850, 0x3545c843850, 0x3235c36b081, 0xf235c36c081,
   0x1686b845650, 0x1586b846650, 0x1ac6b845850, 0x1d46b846850, 0x1e46b845850, 0x646b845650, 0x1e46b845850, 0x1ac6b845850, 0x1e46b845850, 0x1e46b845850, 0x32acc2dc081, 0x195acc2dc081,
   0x16b598418d0, 0x13d59841b10, 0x195acc2dc081, 0x32b598418d0, 0x32b598418d0, 0x32959841ad0, 0x32959841ad0, 0x55998418d0, 0x2ad998418d0, 0x2b599841d10, 0x2ad998418d0, 0x2b599841d10,
   0x2a999841cd0, 0x3274c2eb081, 0x19474c2eb081, 0xb474c2eb081, 0x15ce98418d0, 0xac74c2f3081, 0x15ce98418d0, 0x320e98698d0, 0x320e98698d0, 0x326e9841950, 0x354e98418d0, 0x54e98418d0,
   0x354e98418d0, 0x15ce98418d0, 0x15ce98418d0, 0x354e98418d0, 0x15ce98418d0, 0x156e9841d10, 0x354e98418d0, 0x354e98418d0, 0x354e98418d0, 0x65598418d0, 0x32b598418d0, 0x16b598418d0,
   0x13d59841b10, 0x32b598418d0, 0x32b598418d0, 0x32959841ad0, 0x33559841b10, 0x32b598418d0, 0x32b598418d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_72 : checkChunk 1 72 2
  [0x3466a23a22049, 0x589b28718409, 0x689b20760409, 0x889b30758409, 0xb521b863081, 0x533370758409, 0x656320760409, 0x560e4a5c081, 0x464370758409, 0x654370760409, 0xae2e4a5c081, 0x9e2e4a6c081,
   0x1162c3a68681, 0x22a5860d2d0, 0x3285860c2d0, 0x15a2e4c74081, 0x11a2e5c75081, 0x23458c0d310, 0x23458c0d310, 0x23458c0d310, 0xb13344798409, 0x9d065863081, 0x6ae320760409, 0x8ab330758409,
   0xd605ca6c081, 0xd605ca6c081, 0xd605ca6c081, 0x1ab488098d0, 0x464370758409, 0x654370760409, 0xb5665863081, 0xa666e86b081, 0x6b4370760409, 0x156666863081, 0x116666a6b081, 0x22cc8a09ad0,
   0x153664c74081, 0x226c8a09b10, 0x344c8a098d0, 0x162646644681, 0x344c8a098d0, 0x2c4c8c098d0, 0x32665863081, 0x116666a6b081, 0x116666a6b081, 0x16ac88098d0, 0x162646644681, 0x14ac8a098d0,
   0x116666a6b081, 0x116666a6b081, 0x22cc8a09ad0, 0x22cc8a09ad0, 0x22cc8a09ad0, 0x113665c75081, 0x226c8a09b10, 0x226c8a09b10, 0x162646644681, 0x344c8a098d0, 0x162646644681, 0x162646644681,
   0x344c8a098d0, 0x2c4c8c098d0, 0x2c4c8c098d0, 0x2c4c8c098d0, 0x2c4c8c098d0, 0x2c4c8c098d0, 0x6b6a60760409, 0x393868718409, 0x5ab868718409, 0x72a23863081, 0x6b4a70760409, 0x5acc44758409,
   0x72625863081, 0xf2224a6c081, 0xf2224a6c081, 0xb5223863081, 0x10a5c60c2d0, 0x1322e5c5d081, 0xae2e4a5c081, 0x10a5c60c2d0, 0x116666a6b081, 0xb5665863081, 0x10acc8098d0, 0x204cca09ad0,
   0x204cca09ad0, 0x10acc8098d0, 0x2a2e4a5c081, 0x1722e4c5c081, 0x1685880d2d0, 0x13a5880d310, 0x2a85880e2d0, 0x3345880d310, 0x2b45880e310, 0x3345880d310, 0x2b45880e310, 0x46d320798409,
   0x6553207a0409, 0xb466ca6b081, 0xae664a73081, 0x15466cc73081, 0x32ac88098d0, 0x326c8809b10, 0x354c88098d0, 0x2e4c88098d0, 0x32664a6b081, 0x15466cc73081, 0x15466cc73081, 0x16ac88098d0,
   0x1aa644644681, 0x15cc88098d0, 0x2acc88098d0, 0x2acc88098d0, 0x2a6c8809d10, 0x1aa644644681, 0x354c88098d0, 0x2e4c88098d0, 0x2e4c88098d0, 0x354c88098d0, 0x32664a6b081, 0x15466cc73081,
   0x16ac88098d0, 0x15cc88098d0, 0x15466cc73081, 0x32ac88098d0, 0x2acc88098d0, 0x326c8809b10, 0x354c88098d0, 0x1aa644644681, 0x354c88098d0, 0x2e4c88098d0, 0x354c88098d0, 0x354c88098d0,
   0x2e4c88098d0, 0x2e4c88098d0, 0x354c88098d0, 0x2acc88098d0, 0x2acc88098d0, 0x2a6c8809d10, 0x354c88098d0, 0x354c88098d0, 0x354c88098d0, 0x354c88098d0, 0x354c88098d0, 0x354c88098d0,
   0x6adc607a0409, 0x7262ca6b081, 0xf222ca6c081, 0xf222ca6c081, 0x1085d80d2d0, 0x1722ecc5c081, 0x1085d80d2d0, 0x15466cc73081, 0x10ccd8098d0, 0x284cd8098d0, 0x284cd8098d0, 0xd6a1ca74081,
   0x54a1ca73081, 0x856380e710, 0x1846380d310, 0x1846380d310, 0x10a6380b310, 0x1846380d310, 0x10a6380b310, 0xd6a5ca74081, 0xb5a5c65c081, 0x10b4b809710, 0x1858b809b10, 0x1858b809b10,
   0x10b8b809710, 0x1854b809b10, 0x10b4b809710, 0x6262e86b081, 0x689d04728409, 0x55625863081, 0x156626863081, 0xacc410cad0, 0xb09d44798409, 0x9d225863081, 0xd621d865081, 0xd621d865081,
   0x1ac6810c2d0, 0x15a226863081, 0x13a5810d310, 0xd621d865081, 0xd621d865081, 0x1ac6810c2d0, 0x1ac6810c2d0, 0x1ac6810c2d0, 0x9e2e5865081, 0x1562c3860681, 0x32a5810c2d0, 0x13a5810d310,
   0x1562c3860681, 0x32a5810c2d0, 0x2ac5810c2d0, 0x14cc8109ad0, 0x156666863081, 0x320cc109ad0, 0x156666863081, 0x320cc109ad0, 0x2a0cc109cd0, 0xe2a46845681, 0x13b48109710, 0xd6a5e865081,
   0xd6a5e865081, 0x1ad48109ad0, 0x1ad48109ad0, 0x1ad48109ad0, 0x2c4c8109cd0, 0x2a0cc109cd0, 0x2a0cc109cd0, 0x2a0cc109cd0, 0x2a0cc109cd0, 0x754c447a8409, 0x7262d863081, 0xf222d865081,
   0xf222d865081, 0x1605d10c2d0, 0x5a0ed865081, 0x1560eb860681, 0xa19d10cad0, 0x1305d10d310, 0x2a05d10c2d0, 0x15a06e863081, 0x1310d109710, 0xd606d865081, 0xd606d865081, 0x1a10d109ad0,
   0x1a10d109ad0, 0x1a10d109ad0, 0x140cd109ad0, 0x15666e863081, 0x320cd109ad0, 0x2a0cd109cd0, 0x2c0cd109cd0, 0x2a0cd109cd0, 0x2a0cd109cd0, 0xd681d875081, 0x7281b86b081, 0xe50310d710,
   0xf221d865081, 0xf221d865081, 0xb521b863081, 0x16a4310b310, 0x1e44310d310, 0x1e44310d310, 0x16a4310b310, 0x6215b86b081, 0xc02b70e750, 0xd615e868881, 0x5615b863081, 0xa12b10d710,
   0x1a06b10d310, 0xa12b10d710, 0xa635b86b081, 0x1406b10b350, 0x1a06b10d310, 0x3206b10b310, 0x1406b10b350, 0x1a06b10d310, 0x3206b10b310, 0x1c14b109d50, 0x1414b109750, 0x1a10b109b10,
   0x1a10b109b10, 0x2a10b109710, 0x1a10b109b10, 0x1a10b109b10, 0x2a10b109710, 0x1510b109710, 0x1a10b109b10, 0x2a10b109710, 0x1a10b109b10, 0x2a10b109710, 0x1c14b109d50, 0x1414b109750,
   0x1a14b109b10, 0x1a14b109b10, 0x3214b109710, 0x2a05d70c2d0, 0x2a05d70c2d0, 0x3286b86b081, 0x15686b873081, 0x1610d709ad0, 0x1610d709ad0, 0x2a10d709cd0, 0x3210d709ad0, 0x2a10d709cd0,
   0x2a10d709cd0, 0x2e10d709cd0, 0x3210d709ad0, 0x2a10d709cd0, 0x2a10d709cd0, 0x322eb865081, 0x1722eb866081, 0x1605d70c2d0, 0x1405d70d2d0, 0x2a05d70c2d0, 0x2a05d70c2d0, 0x2a05d70c2d0,
   0x2a05d70c2d0, 0x3210d709ad0, 0x2a10d709cd0, 0x2a10d709cd0, 0x2a10d709cd0, 0x1418d709ad0, 0x2a18d709cd0, 0x2a18d709cd0, 0x2c18d709cd0, 0x2a18d709cd0, 0x2a18d709cd0, 0x3206b70d310,
   0x3206b70d310, 0x1606b70d310, 0x1406b70e350, 0x2a10b709710, 0x2a10b709710, 0x1510b709710, 0x1510b709710, 0x2a10b709710, 0x3210b709710, 0x3214b709710, 0x3214b709710, 0x3214b709710,
   0x1614b709710, 0x3414b709750, 0x1414b709750] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_74 : checkChunk 1 74 2
  [0x15cc18418d0, 0x2acc18418d0, 0x156c1841b10, 0x2a6c1841d10, 0x152c48c18d0, 0x2a2c48c18d0, 0x152c48c18d0, 0x2a2c48c18d0, 0x13d59841b10, 0x32b598418d0, 0x1335e981b10, 0x3235c9418d0,
   0x1335e981b10, 0x3235c9418d0, 0x15ccc8c18d0, 0x2accc8c18d0, 0x156ce981b10, 0x2a6c8809d10, 0x354cc8c18d0, 0x2e4cc8c18d0, 0x2accc8c18d0, 0x2a6c8809d10, 0x354cc8c18d0, 0x354cc8c18d0,
   0x132a09cdd081, 0x16b43841710, 0x22b09cdd081, 0x1a2b0975d081, 0x16b4b981710, 0x16b4b981710, 0x1ad4b809b10, 0x1e54b981b10, 0x1e54b981b10, 0x558b941710, 0x1d58b981b10, 0x1ad8b809b10,
   0x1d58b981b10, 0x1d58b981b10, 0x111a21cdd081, 0x16ac18418d0, 0x32a61adc081, 0x132a61cdd081, 0x16b598418d0, 0x13d59841b10, 0x32b598418d0, 0x33559841b10, 0x33559841b10, 0x55998418d0,
   0x2ad998418d0, 0x2ad998418d0, 0x2a999841cd0, 0x2a999841cd0, 0x2e4c18418d0, 0x16ac18418d0, 0x55998418d0, 0x2ad998418d0, 0x15d998418d0, 0x13d99841b10, 0x2b599841d10, 0x2b599841d10,
   0x54e98418d0, 0x354e98418d0, 0x15ce98418d0, 0x15ce98418d0, 0x156e9841d10, 0x354e98418d0, 0x15ccc8c18d0, 0x2accc8c18d0, 0x354cc8c18d0, 0x2e4cc8c18d0, 0x2accc8c18d0, 0x354cc8c18d0,
   0x354cc8c18d0, 0x2a3642dc081, 0x1aa3642dc081, 0x16acc8c18d0, 0x15ccc8c18d0, 0x2accc8c18d0, 0x54cc8c18d0, 0x2e4cc8c18d0, 0x2accc8c18d0, 0x54e98c18d0, 0x354e98c18d0, 0x320e98e98d0,
   0x54e98c18d0, 0x354e98c18d0, 0x15ce98c18d0, 0x15ce98c18d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_76 : checkChunk 1 76 2
  [0x15d196418d0, 0x2ad196418d0, 0x355196418d0, 0x2e5196418d0, 0x2ad196418d0, 0x355196418d0, 0x355196418d0, 0x15d296418d0, 0x321296618d0, 0x15729641d10, 0x32729641950, 0x321296618d0,
   0x32729641950, 0x355296418d0, 0x2ad196418d0, 0x2a919641cd0, 0x2e5196418d0, 0x328cd2dc081, 0x1958cd2dc081, 0x15d2b641710, 0x15d2b641710, 0x3212b669710, 0x552b641710, 0x3552b641710,
   0x3212b669710, 0x6563641710, 0x32b63641710, 0x32b63641710, 0x559c6418d0, 0x2559c641ad0, 0x55ac6418d0, 0x255ac641cd0, 0x22d0d2dd081, 0x19394d31c081, 0x16b196418d0, 0x15d196418d0,
   0x2ad196418d0, 0x55196418d0, 0x2e5196418d0, 0x2ad196418d0, 0x55196418d0, 0x2e5196418d0, 0x2ad196418d0, 0x55196418d0, 0x2e5196418d0, 0x16b196418d0, 0x15d196418d0, 0x55296418d0,
   0x355296418d0, 0x15d296418d0, 0x15d296418d0, 0x2a31c65d081, 0x17231c65e081, 0x152e0819710, 0x152e0819710, 0x2a2e0819710, 0x152e0819710, 0x2a2e0819710, 0x152e0819710, 0x2a2e0819710,
   0x32a5c65c081, 0x195a5c65c081, 0x16ac8819710, 0x15cc8819710, 0x2acc8819710, 0x354c8819710, 0x2e4c8819710, 0x354c8819710, 0x2e4c8819710, 0x2acc8819710, 0x354c8819710, 0x354c8819710,
   0x17222c65c081, 0x10ae1819710, 0x17232c65e081, 0x10ae1819710, 0x28599819d10, 0x284e1819710, 0x10ae1819710, 0x284e1819710, 0x10ae1819710, 0x304e9819710, 0x10ce9819710] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_78 : checkChunk 1 78 2
  [0x220eca59750, 0x220eca59750, 0x10d9ca59950, 0x2219ca59d50, 0x2235d85e081, 0x18235d858881, 0x10ba1a59710, 0x320e1a59710, 0x320e1a59710, 0x32119a59b10, 0x32119a59b10, 0x10ba1a59710,
   0x1a1a1a59b10, 0x10ba1a59710, 0x32119a59b10, 0x32119a59b10, 0x16119a59b10, 0x3285d65c081, 0x19585d65c081, 0x16b186098d0, 0x15d186098d0, 0x2ad186098d0, 0x355186098d0, 0x2e5186098d0,
   0x355186098d0, 0x2e5186098d0, 0x16b186098d0, 0x15d186098d0, 0x355186098d0, 0x355186098d0, 0x14da0609ad0, 0x2c5a0609cd0, 0x3285d65c081, 0x19585d65c081, 0x16b086098d0, 0x15d086098d0,
   0x2ad086098d0, 0x15708609b10, 0x2a708609d10, 0x355086098d0, 0x2e5086098d0, 0x16b086098d0, 0x15d086098d0, 0x15708609b10, 0x355086098d0, 0x355086098d0, 0x2e5086098d0, 0x2ad086098d0,
   0x2a708609d10, 0x2e5086098d0, 0x116c2565d081, 0x10b0b609710, 0x2850b609710, 0x10b0b609710, 0x285a3609710, 0x116c6565d081, 0x10b0b609710, 0x2850b609710, 0x10b0b609710, 0x2850b609710,
   0x19581d65c081, 0x10d0d6098d0, 0x2850d6098d0, 0x10d0d6098d0, 0x19585d65c081, 0x10d1d6098d0, 0x2851d6098d0, 0x10d1d6098d0, 0x285a5609cd0, 0x2850d6098d0, 0x2850b609710, 0x10b0b609710,
   0x30563609710, 0x10b63609710, 0x2850b609710, 0x10b0b609710] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_80 : checkChunk 1 80 2
  [0x320ecac98d0, 0x220ecac9cd0, 0x3286d85d081, 0x19386d85d081, 0x10b8cac98d0, 0x320ccac98d0, 0x220ccac9ad0, 0x160ccac98d0, 0x10b8cac98d0, 0x2218cac9ad0, 0x10da3ac9b10, 0x3212bac9950,
   0x3210bac9b10, 0x3210bac9b10, 0x3210bac9b10, 0x3210bac9b10, 0x1610bac9b10, 0x321638c9b10, 0x321638c9b10, 0x3214b8c9b10, 0x3214b8c9b10, 0x3214b8c9b10, 0x3214b8c9b10, 0x1614b8c9b10,
   0x10da58c9ad0, 0x2a1a58c9cd0, 0x2a18d8c98d0, 0x2a18d8c98d0, 0x321638c9b10, 0x321638c9b10, 0x321638c9b10, 0x321638c9b10, 0x161638c9b10, 0x321638c9b10, 0x321638c9b10] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_82 : checkChunk 1 82 2
  [0x9e809b2b081, 0x1568098f3081, 0x22c447452d0, 0x22645745310, 0x99829b2b081, 0x1518298f3081, 0x254447462d0, 0x344457052d0, 0x2c4457062d0, 0x14c657452d0, 0x116661aeb081, 0x32a6060c2d0,
   0x2ac6060c2d0, 0x32665745310, 0x344657452d0, 0x1626698f3081, 0x354667442d0, 0x2c4657862d0, 0x354667442d0, 0xcd586501c409, 0xb1a218e3081, 0x2a6618e3081, 0x132661aeb081, 0x15c6c7042d0,
   0x15c6c7042d0, 0x116661aeb081, 0x22c6c60d2d0, 0x22c6c60d2d0, 0x2266c786350, 0x2546c7862d0, 0x12a661af3081, 0x2646c7852d0, 0x2646c7852d0, 0x2646c7852d0, 0x132609aeb081, 0xb56098e3081,
   0x16b417042d0, 0x65197052d0, 0x2ad197062d0, 0x16b197052d0, 0x15d197062d0, 0x2ad197062d0, 0x2ad197062d0, 0x2a9197862d0, 0x15d197062d0, 0x2ad197062d0, 0x2ad197062d0, 0x9e809b2b081,
   0x1568098f3081, 0x22ac12c52d0, 0x226c1345310, 0x15a809d33081, 0x15a809d33081, 0x254c12c62d0, 0x344c12c52d0, 0x2c4c12c62d0, 0x14ac12c52d0, 0x1626098f3081, 0x14ac12c52d0, 0x22ac12c52d0,
   0x146c1306350, 0x344c12c52d0, 0x1626098f3081, 0x344c12c52d0, 0x2c4c12c62d0, 0x344c12c52d0, 0x1616298f3081, 0x344c12c52d0, 0x2c4c12c62d0, 0x2c4c12c62d0, 0x9eb09b23081, 0x191b31ae3081,
   0x32ae12c42d0, 0x326e1345310, 0x344e12c52d0, 0x2c4e12c62d0, 0x14ae12c52d0, 0x162709cf3081, 0x14ae12c52d0, 0x2ace12c42d0, 0x146e1346350, 0x344e12c52d0, 0x161729cf3081, 0x344e12c52d0,
   0x2c4e12c62d0, 0x2c4e12c62d0, 0x13b19305310, 0x1568698f3081, 0x32b193052d0, 0x2ad193062d0, 0x329193452d0, 0x33519305310, 0x15a869d33081, 0x35519303310, 0x2b519306310, 0x35519303310,
   0x2b519306310, 0x2ad193062d0, 0x2b519306310, 0x35519303310, 0x2b519306310, 0x35519303310, 0x132609aeb081, 0x16b432c3310, 0x2a709ae3081, 0x172709ce3081, 0x16b632c3310, 0x14d632c3350,
   0x1ad63346310, 0x1c563346350, 0x1c563346350, 0x552b2c3310, 0x1e52b305310, 0x1ad2b305310, 0x1e52b305310, 0x1e52b305310, 0xcd586501c409, 0xb1a218e3081, 0x111621aeb081, 0x16ac42c42d0,
   0x32a618e3081, 0x116a61af3081, 0x16b5c3042d0, 0x13d5c304350, 0x116a61af3081, 0x22d5c3462d0, 0x22d5c3462d0, 0x22b5c3862d0, 0x2655c343350, 0x559c3042d0, 0x22d9c3452d0, 0x2359c345390,
   0x22d9c3452d0, 0x2359c345390, 0x2559c343390, 0x1568098f3081, 0xb58098eb081, 0x158c12c42d0, 0x264c12c52d0, 0x158c12c42d0, 0x32b09ae3081, 0x19ab09b23081, 0xb5b09ce3081, 0x16ae12c42d0,
   0x9eb09b23081, 0x14ae12c52d0, 0x2ace12c42d0, 0x2ace12c42d0, 0x2a6e1386310, 0x2c4e12c62d0, 0x54e12c42d0, 0x2e4e12c42d0, 0x16ae12c42d0, 0x14ae12c52d0, 0x2c4e12c62d0, 0x14ae12c52d0,
   0x146e1346350, 0x2c4e12c62d0, 0x2c4e12c62d0, 0x2c4e12c62d0, 0x65193052d0, 0x2ad193062d0, 0x16b193052d0, 0x13b19305310, 0x2ad193062d0, 0x2ad193062d0, 0x2a9193862d0, 0x2b519306310,
   0x2e519303310, 0x2e519303310, 0x9e22d323081, 0xa89d04718409, 0x1562262e3081, 0x1152262eb081, 0x11ac4b042d0, 0x9d80e32b081, 0xb09d44798409, 0x8c82e2eb081, 0x14a81b333081, 0x1aa44b042d0,
   0x13c45d05310, 0x16221b373081, 0x13c45d05310, 0x1152262eb081, 0x1aa44b042d0, 0x1aa44b042d0, 0x13a19305310, 0x10a1662eb081, 0x13a19305310, 0x11614e2eb081, 0x11a1c7042d0, 0x10a1662eb081,
   0x11a1c7042d0, 0x2941c7042d0, 0x13b19305310, 0x1163662eb081, 0x11d1d7052d0, 0x1163662eb081, 0x11d1d7052d0, 0x2951d7062d0, 0x13c5dd05310, 0x18a95b32b081, 0x13c5dd05310, 0x18a95b32b081,
   0x32a5c7042d0, 0x2ac5c7042d0, 0x2b45810e310, 0x2ac5c7042d0, 0x2ac5c7042d0, 0xa89d04718409, 0xb580b32b081, 0x11560e2eb081, 0x16a43b03310, 0x14c2b303350, 0x11614e2eb081, 0x11c2bb03310,
   0x11614e2eb081, 0x11c2bb03310, 0x1942bd05310, 0x14c6bb03350, 0x19494b36b081, 0x1ac6bd05310, 0x1ac6bd05310, 0x1ac6bd05310, 0x1ac6bd05310, 0xad4c44b98409, 0xb52252e3081, 0x1152262eb081,
   0x16ac13042d0, 0x13a19305310, 0x10a1662eb081, 0x13a19305310, 0x10a1662eb081, 0x32a193042d0, 0x2ac193042d0, 0x13b19305310, 0x1163662eb081, 0x32b193052d0, 0x2ad193062d0, 0x2b519306310,
   0x2ad193062d0, 0x15680b333081, 0xb580b32b081, 0x16ac13042d0, 0x15680b333081, 0xb580b32b081, 0x16b413042d0, 0x2e4c13042d0, 0x16ac13042d0, 0x13a19305310, 0x2b419306310, 0x13a19305310,
   0x2ac193042d0, 0x2ac193042d0, 0x2ac193042d0, 0x2ac193042d0, 0x13b19305310, 0x2ad193062d0, 0x2ad193062d0, 0x2ad193062d0, 0x2ad193062d0, 0x13b59306310, 0x33559304350, 0x13b59306310,
   0x32b593042d0, 0x32b593042d0, 0x14c5d7052d0, 0x18a9452c3881, 0x32a5c7042d0, 0x2ac5c7042d0, 0x2ac5c7042d0, 0x2ac5c7042d0, 0x15c5c7042d0, 0x19094d2c3881, 0x32a5c7042d0, 0x2ac5c7042d0,
   0x2ac5c7042d0, 0x2ac5c7042d0, 0x2ad197062d0, 0x14b597062d0, 0x32b597042d0, 0x32b597042d0, 0x13b19305310, 0x11635b32b081, 0x32b193052d0, 0x2ad193062d0, 0x13b59306310, 0x18a95b32b081,
   0x13b59306310, 0x32b593042d0, 0x2b519306310, 0x2ad193062d0, 0x2ad193062d0, 0x2ad193062d0, 0x33559304350, 0x32b593042d0, 0x14dab303350, 0x1adab305310, 0x1ad2b305310, 0x1ab73306310,
   0x13b19305310, 0x2ad193062d0, 0x2b519306310, 0x2ad193062d0, 0x1ab33305310, 0x1ab33305310, 0x1c573306350, 0x1ab73306310, 0x13b19305310, 0x2ad193062d0, 0x32b193052d0, 0x13b59306310,
   0x33559304350, 0x13b59306310] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_84 : checkChunk 1 84 2
  [0x46e2e8918409, 0x8562e881d409, 0x9ea64a73081, 0x9ea64a73081, 0x190a5ca43881, 0x1ab6021e310, 0x1ab6021e310, 0x1c56021e350, 0x1c56021e350, 0x32664a6b081, 0x15466cc73081, 0x16ae021d310,
   0x14ce021e350, 0x2ace021e310, 0x344e021d390, 0x2c4e021e350, 0x14a5ca73081, 0x19aa44a43881, 0x16b1821b310, 0x15d1821b310, 0x190a5ca43881, 0x32b1821b310, 0x2ad1821b310, 0x3291821b350,
   0x3551821b310, 0x19aa44a43881, 0x3551821b310, 0x2e51821b310, 0x3551821b310, 0x3551821b310, 0x2e51821b310, 0x2ad1821b310, 0x3551821b310, 0x3551821b310, 0x8d6a6881d409, 0x5ac2ca6b081,
   0x15a22cc73081, 0x10cec21c350, 0x150c6cc43881, 0x10d5c21b350, 0x2059c21b350, 0x190a5ca43881, 0x54a1ca73081, 0x10b1921b310, 0x204e921d310, 0x10ae121d310, 0x190a5ca43881, 0xb0a5ca43881,
   0x10b6121b310, 0x284e121e310, 0x10ae121d310, 0x2851921b310, 0x10b1921b310, 0x5a82e86b081, 0x889cc5958409, 0x5581b86b081, 0x15681b873081, 0x11b1811b310, 0x9d225863081, 0x15621b863081,
   0x1ac6811d310, 0x14c5811b350, 0x15621b863081, 0x1ac6811d310, 0x1ac6811d310, 0x15d1811b310, 0x15685b873081, 0x11b1811b310, 0x15685b873081, 0x11b1811b310, 0x2951811b310, 0x14c5811b350,
   0x195a5b863081, 0x32a5811b310, 0x2ac5811b310, 0x2ac5811b310, 0x2ac5811b310, 0x1415911b350, 0x15606b863081, 0x3211911b310, 0x2a11911b310, 0x1511911b310, 0x15686b873081, 0x3211911b310,
   0x2a11911b310, 0x2a11911b310, 0x1415911b350, 0x2a11911b310, 0x2a11911b310, 0x2a11911b310, 0x2a11911b310, 0x1511911b310, 0x2a11911b310, 0x2a11911b310, 0x2a11911b310, 0x2a11911b310,
   0x1415911b350, 0x3215911b310, 0x3215911b310] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_86 : checkChunk 1 86 2
  [0x3231ca6b081, 0x15a32cc73081, 0x16a6060c2d0, 0x14a6060d2d0, 0x2ac6060c2d0, 0x3446060d2d0, 0x2c46060e2d0, 0x14a5ca73081, 0x19aa44a43881, 0x1691860d2d0, 0x1591860e2d0, 0x190a5ca43881,
   0x3291860d2d0, 0x2a91860e2d0, 0x3291860d2d0, 0x2a91860e2d0, 0x3545860c2d0, 0x2645860d2d0, 0x1585860c2d0, 0x14a5860d2d0, 0x22a5860d2d0, 0x22a5860d2d0, 0x2a85860c2d0, 0x2c45860e2d0,
   0x2545860e2d0, 0x2545860e2d0, 0x8d6a6881d409, 0x5ac2ca6b081, 0x15a22cc73081, 0x9c22ca6b081, 0x10a5c60c2d0, 0x15a32cc73081, 0x10c6c60c2d0, 0x150c6cc43881, 0x10b5c60c2d0, 0x2045c60d2d0,
   0x10a5c60c2d0, 0x190a5ca43881, 0x54a1ca73081, 0x10d2b60d310, 0x2046b60d310, 0x10a6360d310, 0x10a6360d310, 0x2846360e310, 0x10a6360d310, 0x3056360c350, 0x10b6360e310, 0x2a31ba63081,
   0x17231bc63081, 0x16b6060c2d0, 0x14b6060e2d0, 0x32b6060c2d0, 0x14b6060e2d0, 0x32b6060c2d0, 0x3546060c2d0, 0x2e46060c2d0, 0x2c46060e2d0, 0x2c46060e2d0, 0x2c46060e2d0, 0x3285b86b081,
   0x15685b873081, 0xb585b86b081, 0x1692860d2d0, 0xae85b873081, 0x1592860e2d0, 0x3292860d2d0, 0x3292860d2d0, 0x3272860d310, 0x1572860e310, 0x3285b86b081, 0x15685b873081, 0x1692860d2d0,
   0x1592860e2d0, 0x1aa843843881, 0x1592860e2d0, 0x3292860d2d0, 0x1572860e310, 0x23558226350, 0x3546860c2d0, 0x2646860d2d0, 0x1586860c2d0, 0x14c6860d2d0, 0x3446860d2d0, 0x14c6860d2d0,
   0x1466860e350, 0x3446860d2d0, 0x3446860d2d0, 0x3446860d2d0, 0x3291860d2d0, 0x2a91860e2d0, 0x1691860d2d0, 0x1591860e2d0, 0x2a91860e2d0, 0x2a91860e2d0, 0x2a91860e2d0, 0x16b1860d2d0,
   0x32b1860d2d0, 0x32b1860d2d0, 0x3291860d2d0, 0x2a91860e2d0, 0x23558226350, 0x2a91860e2d0, 0x23558226350, 0x32b1860d2d0, 0x116a23a73081, 0x10d2b60d310, 0x2046b60d310, 0x10a6360d310,
   0x2846360e310, 0x116a63a73081, 0x10d2b60d310, 0x2046b60d310, 0x10c6b60d310, 0x3056360c350, 0x13222ba6b081, 0xb422ba63081, 0x1091d60d2d0, 0x15682b873081, 0x1091d60d2d0, 0x2045d60d2d0,
   0x1085d60c2d0, 0x17232bc63081, 0x10da560c2d0, 0x2846560c2d0, 0x2851d60e2d0, 0x1091d60d2d0, 0x2851d60e2d0, 0x2853360e310, 0x10d2b60d310, 0x10d2b60d310, 0x2853360e310, 0x10d2b60d310,
   0x3056360c350, 0x10b6360e310, 0x3052b60d310, 0x10d2b60d310, 0x10d2b60d310, 0x3052b60d310, 0x10d2b60d310, 0x9e226a63081, 0x14ae00cd2d0, 0x11621ba6b081, 0x11621ba6b081, 0x22ce80cd2d0,
   0x22ce80cd2d0, 0x22ce80cd2d0, 0x13d280cd310, 0x1aa843a43881, 0x13d280cd310, 0x19481ba6b081, 0x329280cd2d0, 0x2a9300ce2d0, 0x9e226a63081, 0x13a600cd310, 0x1a221ba6b081, 0xa621ba6b081,
   0x13a600cd310, 0x22c680cd2d0, 0x22c680cd2d0, 0x13a600cd310, 0x234680cd310, 0x13a600cd310, 0x22c680cd2d0, 0x22c680cd2d0, 0x14ae00cd2d0, 0x19031ba43881, 0x32ae00cc2d0, 0x2ace00cc2d0,
   0x13a600cd310, 0x1a231ba6b081, 0x13a600cd310, 0x2ac600cc2d0, 0x2b4600ce310, 0x2ac600cc2d0, 0x14ae00cd2d0, 0x2ace00cc2d0, 0x2ace00cc2d0, 0x2ace00cc2d0, 0x2ace00cc2d0, 0x335600cc350,
   0x32b600cc2d0, 0x32b600cc2d0, 0x13a600cd310, 0x2b4600ce310, 0x13a600cd310, 0x2ac600cc2d0, 0x2ac600cc2d0, 0x140630cb350, 0x1103a3a43a81, 0x320630cb310, 0x2a0630cb310, 0x140630cb350,
   0x2a0630cb310, 0x2a0630cb310, 0x140630cb350, 0x2a0630cb310, 0x2a0630cb310, 0x2a0630cb310, 0x2a0630cb310, 0x321630cb310, 0x321630cb310, 0x140630cb350, 0x2a0630cb310, 0x2a0630cb310,
   0x130650cd310, 0x1a211ba6b081, 0x130650cd310, 0x2a0650cc2d0, 0x140e50cd2d0, 0x2a0e50cc2d0, 0x2b0650ce310, 0x130650cd310, 0x2b0650ce310, 0x130650cd310, 0x2a0650cc2d0, 0x2a0650cc2d0,
   0x140e50cd2d0, 0x2a0e50cc2d0, 0x2a0e50cc2d0, 0x2b1a50cc390, 0x2a1a50cc2d0, 0x140630cb350, 0x2c0630cb350, 0x140630cb350, 0x2a0630cb310, 0x320630cb310, 0x141630cb350, 0x321630cb310,
   0x321630cb310, 0x140630cb350, 0x2c0630cb350, 0x140630cb350] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_88 : checkChunk 1 88 2
  [0x3285d7442d0, 0x545c7442d0, 0x3545c7442d0, 0x55997442d0, 0x3545e7442d0, 0x13959344350, 0x329593442d0, 0x2b599384350, 0x329593442d0, 0x559c3442d0, 0x1a9ab384350, 0x323ab323081,
   0x1723ab323081, 0x169593442d0, 0x55993442d0, 0x2a9993842d0, 0x65593442d0, 0x329593442d0, 0x6563344350, 0x1e563344350, 0x65593442d0, 0x329593442d0, 0x169593442d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_90 : checkChunk 1 90 2
  [0x13c6cac4350, 0x3286eac42d0, 0x3286eac42d0, 0x32a66ac42d0, 0x3274d2e3081, 0x19474d2e3081, 0x1686bac4350, 0x646bac4350, 0x3286bac4350, 0x6463ac4350, 0x32063acc350, 0x2ba1ac42d0,
   0x32065acc2d0, 0x64e9ac42d0, 0x328e9ac42d0, 0x29a9ac42d0, 0x3286bac4350, 0x10da9ae42d0, 0x328e92c42d0, 0x2b474cc4350, 0x2ace12c42d0, 0x335612c4350, 0x29ab2c4350, 0x2a873cc4350,
   0x65632c4350, 0x321632e4350, 0x54e12c42d0, 0x2e4e12c42d0, 0x65612c42d0, 0x32b612c42d0, 0x54e92c42d0, 0x354e92c42d0, 0x54e12c42d0, 0x2e4e12c42d0, 0x29ab2c4350, 0x354ec2c42d0,
   0x29ab2c4350, 0x2a873cc4350] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_92 : checkChunk 1 92 2
  [0x14a73a63081, 0x1099935c350, 0x3215935c350, 0x1099d35c390, 0x3215935c350, 0x3215935c350, 0x1099935c350, 0x1a17135c350, 0x3215935c350, 0x1a17435c350, 0x160f435c350] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_94 : checkChunk 1 94 2
  [0x1a3a6a63081, 0x3206bacc350, 0x32063acc350, 0x16075acc2d0, 0x3206bacc350, 0x1086bccc350, 0x2a063ccc350, 0x2a0f5ccc2d0, 0x2a0e5ccc2d0, 0x10973ccc350, 0x1086bccc350] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_96 : checkChunk 1 96 2
  [0x3205c74c2d0, 0x3215c74c2d0, 0x3205e74c2d0, 0x3215e74c2d0, 0x3216374c350, 0x3215e74c2d0, 0x3216674c2d0, 0x3216674c2d0, 0x3215c74c2d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_98 : checkChunk 1 98 2
  [0x109abacc350, 0x3206bacc350, 0x3206bacc350, 0x16075acc2d0, 0x320ecacc2d0, 0x689d25143409, 0xb5841728681, 0x46d323183409, 0x655325183409, 0xb1b01720681, 0xa1b01770681, 0xd1b01b20681,
   0x32a63644650, 0x32665644a50, 0xa1b01770681, 0xd1b01b20681, 0x35463644650, 0x34463645650, 0x2c463646650, 0x1aa641720681, 0x132641728681, 0x16b4b704650, 0x14b4b706650, 0x115641728681,
   0x22d4b746650, 0x22d4b746650, 0x2274c786a50, 0x1474e746850, 0x162641770681, 0x2274c786a50, 0x2274c786a50, 0x2274c786a50, 0x102749728681, 0x85709720681, 0x16a44644650, 0x142709720681,
   0x85709720681, 0x15c6c644650, 0x22d8c745650, 0x15d8c704650, 0x689d25143409, 0xb5841728681, 0x132641728681, 0x132641728681, 0x16ac4304650, 0x1aa641720681, 0x132641728681, 0x16b5c383850,
   0x13d5c346850, 0x22d5821ba50, 0x2355c386a50, 0x2355c386a50, 0x2355c386a50, 0x2355c386a50, 0x46d323183409, 0x655325183409, 0xb1b01720681, 0xa1b01770681, 0xd1b01b20681, 0x32ae021c650,
   0x326e0224a50, 0x344e5345650, 0x2c4e5386650, 0x151701720681, 0x151701720681, 0x151701720681, 0x16ae021c650, 0x161701770681, 0x14ce5345650, 0x2ace021c650, 0x2ace021c650, 0x2a6e0224c50,
   0x161701770681, 0x344e5345650, 0x2c4e5386650, 0x2c4e5386650, 0x2c4e5386650, 0x195841728681, 0xf2841b28681, 0x16acc304650, 0x14ccd305650, 0xd6841b28681, 0x22ccc345650, 0x22ccc345650,
   0x226cc386a50, 0x344cd305650, 0xea841b30681, 0x254cc346650, 0x2c4cd306650, 0x254cc346650, 0x54cc304650, 0x264cc345650, 0x264cc345650, 0x2c4cd306650, 0x22ccc345650, 0x22ccc345650,
   0x226cc386a50, 0x2c4cd306650, 0x254cc346650, 0x254cc346650, 0x2c4cd306650, 0x254cc346650, 0x254cc346650, 0x6b5865183409, 0x86a61760681, 0x102661768681, 0x102661768681, 0x16ac4304650,
   0x102661768681, 0x16b5c383850, 0xc2a61960681, 0x16acc304650, 0x264cc345650, 0x264cc345650, 0xc2989b28681, 0x86949728681, 0x16b03305650, 0x1e503345850, 0x1e503345850, 0x16b03305650,
   0x1d5a3384a50, 0x15da3344650, 0xc2b09b20681, 0x85b09720681, 0x16b63384650, 0x1d5a3384a50, 0x1d5a3384a50, 0x15da3344650, 0x1e50b345850, 0x16b0b305650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_100 : checkChunk 1 100 2
  [0x646b82581a049, 0x346e82581a049, 0x54971c103409, 0x50975c143409, 0x689b2c103409, 0x8d8c3328681, 0x8c8c3368681, 0xea946304681, 0xca946328681, 0xb505cc5850, 0xa8971c103409, 0x689b2c103409,
   0xb52c3320681, 0xa62c3368681, 0xd5305320681, 0x22c43ac3a50, 0x328438c3a50, 0xe2306368681, 0xea306320681, 0x23444ac6a50, 0x23444ac6a50, 0x23444ac6a50, 0xa6303368681, 0x6ae32c103409,
   0x8db03320681, 0xcad05320681, 0x22c0b2c3a50, 0xa6b03370681, 0x6ad334103409, 0x8db03320681, 0xcab06320681, 0x32b0b2c3850, 0x14ccd2c5850, 0xd5305320681, 0x22ccc2c6a50, 0x22ccc2c6a50,
   0x6adc74103409, 0x5ad65c103409, 0x858cb328681, 0x10274e328681, 0x8570d320681, 0x16a448c3850, 0xa60cb368681, 0x13a0c2c5850, 0x1150cb328681, 0x1150cb328681, 0x22c0c2c3a50, 0x22c0c2c3a50,
   0x2ac0c2c3850, 0xae8cb330681, 0x13b4c2c6850, 0x1568cb330681, 0x1568cb330681, 0x22d4c2c3a50, 0x22d4c2c3a50, 0x32b4c2c3850, 0x15ccc2c6850, 0x22ccc2c6a50, 0x2accc2c6850, 0x65632c103409,
   0x65632c103409, 0x8cd44368681, 0xa8d4c384681, 0xcad44368681, 0x321632e3a50, 0x13b662c4c50, 0x335662c4a50, 0x335662c4a50, 0xf2344368681, 0xf2344368681, 0x15ce02e4a50, 0x14ce52c6a50,
   0x2a0e52e4c50, 0x354e62c4a50, 0x2e4e52c4c50, 0x8cac4370681, 0x18aac4344681, 0x16b0b2c3850, 0x13d0d2c5850, 0x18aac4344681, 0x32b0b2c3850, 0x2ad0b2c3850, 0x3290b2c3a50, 0x3350d2c5850,
   0x18aac4344681, 0x3350d2c5850, 0x2b50d2c6850, 0x2b50d2c6850, 0x64cc2c5850, 0x254cc2c6a50, 0x22ccc2c6a50, 0x254cc2c6a50, 0x254cc2c6a50, 0x84acc370681, 0x190acc344681, 0x16b4c2c3850,
   0x13b4c2c6850, 0x190acc344681, 0x22d4c2c3a50, 0x22d4c2c3a50, 0x64cc2c5850, 0x254cc2c6a50, 0x22ccc2c6a50, 0xc2d4c368681, 0xc2d4c368681, 0x84d4c368681, 0x14d632c3a50, 0xa8d4c384681,
   0x14d632c3a50, 0x321632e3a50, 0x321632e3a50, 0x45a32c3a50, 0x2c5a32c3c50, 0x14da32c3a50, 0x14da32c3a50, 0x550b2c3850, 0x2e50b2c3850, 0x16b0b2c3850, 0x15d0b2c3850, 0x2ad0b2c3850,
   0x2ad0b2c3850, 0xa8971c103409, 0x689b2c103409, 0xb52c3320681, 0xa62c3368681, 0x689b2c103409, 0xd5305320681, 0xd5305320681, 0x22ac4c45650, 0xd4346360681, 0x226c4a46a50, 0x344e005d650,
   0xe2306368681, 0x344e005d650, 0x2c4e005e650, 0xa8971c103409, 0x689b2c103409, 0xa8971c103409, 0x8d8c3328681, 0xb0975c183409, 0xae8c3330681, 0xca946328681, 0x14a8c3330681, 0x1ab03c45850,
   0x14c8c3370681, 0x32705a43850, 0x1aa8c3304681, 0x33528065650, 0x2b530066650, 0x2b530066650, 0x1aa2c3320681, 0xf2305320681, 0x1322c3328681, 0x15843644650, 0x1622c3370681, 0x13a44a44650,
   0xd5305320681, 0x1152c3328681, 0x1aa43845850, 0x1aa43845850, 0x1aa43845850, 0x1542c3360681, 0x22644a43a50, 0x22644a43a50, 0x1622c3370681, 0x23444c45650, 0xe2306368681, 0x1622c3370681,
   0x1c443c45850, 0x23444c45650, 0x23444c45650, 0x23444c45650, 0x1c443c45850, 0x1c443c45850, 0xa6303368681, 0x65632c103409, 0xd5305320681, 0xcad05320681, 0x22c1ca43a50, 0xa6b03370681,
   0xcab06320681, 0x32b1ea43850, 0x13a5c845850, 0xd5305320681, 0x22c5ca43a50, 0x22c5ca43a50, 0x1622c3370681, 0x13a1c845850, 0x1152c3328681, 0x1152c3328681, 0x22c1ca43a50, 0x10acc3328681,
   0x10acc3328681, 0x22c1ca43a50, 0x22c1ca43a50, 0x22c1ca43a50, 0x13d1dc45850, 0x1152c3328681, 0x32b1ea43850, 0x1152c3328681, 0x32b1ea43850, 0x2ad1dc43850, 0x1aa8c3304681, 0x13d1dc45850,
   0x14a8c3330681, 0x14a8c3330681, 0x32b1ea43850, 0x2ad1dc43850, 0x2ad1dc43850, 0x2345ca46a50, 0x22c5ca43a50, 0x22c5ca43a50, 0x22c5ca43a50, 0x22c5ca43a50, 0x6b4a74143409, 0x862e3360681,
   0xc2366360681, 0x1022e3368681, 0x16a44644650, 0xa8363384681, 0xca166360681, 0x22c1ca43a50, 0x13a5c845850, 0x22c5ca43a50, 0x12a0e33b0681, 0x13a1c845850, 0x10a0e3368681, 0x10a0e3368681,
   0x22c1ca43a50, 0x22c1ca43a50, 0x22c1ca43a50, 0x13b5c846850, 0x1162e3368681, 0x22d5cc43a50, 0x22d5cc43a50, 0x2345ca46a50, 0x22c5ca43a50, 0x22c5ca43a50, 0xc294e328681, 0x858cb328681,
   0x16903645650, 0xc294e328681, 0x1428cb330681, 0x858cb328681, 0x16903645650, 0x1e443845850, 0x1e443845850, 0x15843644650, 0xa610b368681, 0x14a23645650, 0xd510d320681, 0xd510d320681,
   0x1ac23a44a50, 0x1ac23a44a50, 0x2ac23644650, 0xa6b0b370681, 0x14b63646650, 0x1ad63c44a50, 0x32b63644650, 0x14a63645650, 0x1ac63a44a50, 0x2ac63644650, 0x1c423a46a50, 0x14a23645650,
   0x1ac23a44a50, 0x1ac23a44a50, 0x2ac23644650, 0x1ac23a44a50, 0x1ac23a44a50, 0x2ac23644650, 0x14b63646650, 0x1ad63c44a50, 0x32b63644650, 0x1ad63c44a50, 0x32b63644650, 0x1c16306ea50,
   0x14b63646650, 0x1ad63c44a50, 0x1ad63c44a50, 0x32b63644650, 0x65632c103409, 0x65632c103409, 0x8cd44368681, 0xa8d4c384681, 0xcad44368681, 0x32b63644650, 0x32766644a50, 0x14766646a50,
   0x32766644a50, 0xf2344368681, 0xf2344368681, 0x16a63644650, 0x14a63645650, 0xd4344368681, 0x32a63644650, 0x2ac63644650, 0x32665644a50, 0x34463645650, 0xea3443b0681, 0x34463645650,
   0x2c463646650, 0x2c463646650, 0x8cac4370681, 0x18aac4344681, 0x16b18665850, 0x15d18666850, 0x18aac4344681, 0x32b1e645850, 0x2ad1d646850, 0x1591e646a50, 0x2ad1d646850, 0x645c645850,
   0x2545c646a50, 0x22c5c646a50, 0x22c5c646a50, 0x2c45d646850, 0x2545c646a50, 0xc2364368681, 0xc2364368681, 0x15c6c644650, 0x15c6c644650, 0x22c6c645650, 0x645c645850, 0x2545c646a50,
   0x22c5c646a50, 0xc2d4c368681, 0xc2d4c368681, 0x84d4c368681, 0x16b63644650, 0xa8d4c384681, 0x14b63646650, 0x32b63644650, 0x32b63644650, 0x5463644650, 0x2e463644650, 0x16a63644650,
   0x14a63645650, 0x2ac63644650, 0x2ac63644650, 0x6563644650, 0x32b63644650, 0x16b63644650, 0x14b63646650, 0x32b63644650, 0x32b63644650, 0x18ab03320681, 0x18ab03320681, 0x16b18665850,
   0x15d18666850, 0x2ad1d646850, 0x16b18665850, 0x32b1e645850, 0x645c645850, 0x2545c646a50, 0x22c5c646a50, 0x2c45d646850, 0x2c45d646850, 0x1aa343320681, 0x132343328681, 0x1692b645650,
   0x1592b646650, 0x116343328681, 0x3292b645650, 0x3292b645650, 0x3272e645850, 0x3272e645850, 0x18a943328681, 0x18a943328681, 0x18a943328681, 0x1692b645650, 0x1aa943304681, 0x1592b646650,
   0x3292b645650, 0x3292b645650, 0x3272e645850, 0x3355c304a50, 0x546b644650, 0x2646b645650, 0x2646b645650, 0x3446b645650, 0x22c6b645650, 0x22c6b645650, 0x2266c645c50, 0x3446b645650,
   0x3446b645650, 0x3446b645650, 0x651d645850, 0x2ad1d646850, 0x2ad1d646850, 0x2ad1d646850, 0x32b1e645850, 0x32b1e645850, 0x651d645850, 0x2ad1d646850, 0x2ad1d646850, 0x3354c304650,
   0x2ad1d646850, 0x2ad1d646850, 0x32b1e645850, 0x3354c304650, 0x32b1e645850, 0x32b1e645850, 0x645c645850, 0x2545c646a50, 0x182363360681, 0x102363368681, 0x15dac644650, 0x15dac644650,
   0x22dac645650, 0x546c644650, 0x2646c645650, 0x2646c645650, 0x2546c646650, 0x2b5c646850, 0x22d5c646a50, 0x22d5c646a50, 0x182b0b320681, 0x182b0b320681, 0x1611d665850, 0x1611d665850,
   0x2ad1d646850, 0x445d645850, 0x22c5d646a50, 0x22c5d646a50, 0x651d645850, 0x2ad1d646850, 0x2ad1d646850, 0x2ad1d646850, 0x651d645850, 0x2ad1d646850, 0x2ad1d646850, 0x1c54b306a50,
   0x2ad1d646850, 0x2ad1d646850, 0x6563644650, 0x32b63644650, 0x16b63644650, 0x14b63646650, 0x652b645650, 0x3292b645650, 0x1692b645650, 0x1592b646650, 0x3292b645650, 0x3292b645650,
   0x652b645650, 0x3292b645650, 0x3292b645650, 0x1692b645650, 0x1c5ab305c50, 0x1592b646650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_102 : checkChunk 1 102 2
  [0x689945903409, 0x589943903409, 0xb5305660681, 0x689945903409, 0x889d43943409, 0x54946668681, 0xf2345860681, 0x116346668681, 0xb5305660681, 0x16a60624650, 0xc55383903409, 0x655385903409,
   0x8486e668681, 0xae843870681, 0xd5846868681, 0x22c58a23a50, 0x22a58a23c50, 0x23458a26a50, 0x23458a26a50, 0x194645660681, 0x115646668681, 0xb4645660681, 0x16a58a23850, 0xa5646668681,
   0x13a58c25850, 0x22c58a23a50, 0x2ac58c23850, 0x32a58a23850, 0x162646644681, 0x23458a26a50, 0x23458a26a50, 0x2b458066850, 0x2b458066850, 0xc54343943409, 0x654345943409, 0xb5305660681,
   0xa5306668681, 0xd6306a60681, 0x22ac8225650, 0x226c8226a50, 0x254c8226650, 0x264c8225650, 0x195305660681, 0xea306a60681, 0x156306660681, 0x16ac8224650, 0x162303c70681, 0x15cc8224650,
   0x22ac8225650, 0x22ac8225650, 0x226c8226a50, 0x162303c70681, 0x254c8226650, 0x264c8225650, 0x264c8225650, 0x254c8226650, 0x8486e668681, 0xd5846868681, 0x8486e668681, 0x16ac8224650,
   0xae843870681, 0x15cc8224650, 0xd5846868681, 0x156843870681, 0x22ac8225650, 0x22ac8225650, 0x2acc8224650, 0x154843c70681, 0x226c8226a50, 0x2a6c8226850, 0x354c8224650, 0x254c8226650,
   0x354c8224650, 0x8486e668681, 0xd5846868681, 0x156843870681, 0x13b48224650, 0x1aa843a44681, 0x13b48224650, 0xd5846868681, 0x156843870681, 0x1ab48226850, 0x1ab48226850, 0x1ab48226850,
   0x154843c70681, 0x22748223a50, 0x22748223a50, 0x23548226650, 0x23548226650, 0x23548226650, 0x354c8224650, 0x264c8225650, 0x264c8225650, 0x16ac8224650, 0x254c8226650, 0x15cc8224650,
   0x22ac8225650, 0x22ac8225650, 0x2acc8224650, 0x226c8226a50, 0x2a6c8226850, 0x254c8226650, 0x354c8224650, 0x254c8226650, 0x254c8226650, 0x354c8224650, 0xf206d860681, 0x7212d660681,
   0xb406d660681, 0x7212d660681, 0xd423624650, 0xc23ad860681, 0x8632d660681, 0x8632d660681, 0x852b625650, 0xc286e868681, 0x429ae668681, 0x429ae668681, 0x10a63624650, 0x1846bc25850,
   0x1846bc25850, 0x10a63624650, 0x10a63624650, 0xc286e868681, 0x8486e668681, 0x10a63624650, 0x18463a24a50, 0x10a63624650, 0x10a63624650, 0xc232ea60681, 0x8632d660681, 0x10b0b225650,
   0x1850b225850, 0x1850b225850, 0x10b0b225650, 0x1850b225850, 0x10b0b225650, 0x10b0b225650, 0x1854b226850, 0x1854b226850, 0x10b4b224650, 0x61636e903409, 0x85a64670681, 0x154644670681,
   0xb4644668681, 0x16a60624650, 0xf2304a68681, 0x16b48624650, 0xd4a44a70681, 0x16b48624650, 0x2ad08626650, 0x16b08625650, 0xc2c6ca68681, 0x42d2c668681, 0x10a63624650, 0x2046b625650,
   0x10a63624650, 0x10a63624650, 0xc2c6ca68681, 0x84c6c668681, 0x10a63624650, 0x28463624650, 0x10a63624650, 0x10a63624650, 0x2850b626650, 0x10b0b625650, 0x2054b626650, 0x10b4b624650,
   0x156843870681, 0x16b58223850, 0x2e518223850, 0x16b18223850, 0x172303c60681, 0x16ac8224650, 0x264c8225650, 0x264c8225650, 0x156843870681, 0xb5843868681, 0x16b18223850, 0x156843870681,
   0x156843870681, 0x16b58223850, 0x2e518223850, 0x2e518223850, 0x16b18223850, 0x264c8225650, 0x16ac8224650, 0x1ab48226850, 0x1ab48226850, 0x1022eba68681, 0x862eb860681, 0x10b0b225650,
   0x14286b870681, 0x428eb868681, 0x10b4b224650, 0x1850b225850, 0x1850b225850, 0x10b0b225650, 0x14286b870681, 0x10b63224650, 0x185a3224a50, 0x10ba3224650, 0x14232bc60681, 0x10b0b225650,
   0x1850b225850, 0x1850b225850, 0x1850b225850, 0x10b0b225650, 0x1854b226850, 0x1854b226850, 0x1850b225850, 0x10b0b225650, 0x10b0b225650, 0x1854b226850, 0x1854b226850, 0x10b4b224650,
   0x18563224a50, 0x10b63224650, 0x1850b225850, 0x10b0b225650, 0x1852b225850, 0x10d2b225650, 0x10d2b225650, 0x185ab225850, 0x185ab225850, 0x10dab224650, 0xa6343868681, 0xd6345860681,
   0x32b080e3850, 0x15cc80e6850, 0x22cc80e6a50, 0xa5a43870681, 0x13b080e5850, 0xd5a46860681, 0x195a43860681, 0x32b080e3850, 0x2ad080e3850, 0x2ad080e3850, 0x13b480e6850, 0xd5846868681,
   0x22d480e3a50, 0x22d480e3a50, 0x15cc80e6850, 0x22cc80e6a50, 0x2acc80e6850, 0xc23ad860681, 0x862eb860681, 0x862eb860681, 0xd5030e3850, 0xc286e868681, 0x428eb868681, 0x16a430e3850,
   0x254430e3a50, 0x16a430e3850, 0x16a430e3850, 0x1423ab860681, 0x1510b2e3850, 0x2a10b2e3850, 0x2a10b2e3850, 0x1510b2e3850, 0x2214b2e3a50, 0x2a10b2e3850, 0x1510b2e3850, 0x3212b2e3850,
   0x1512b2e3850, 0x1512b2e3850, 0x221ab2e3c50, 0x151ab2e3850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_104 : checkChunk 1 104 2
  [0x13a58065850, 0x156846644681, 0x22c58063a50, 0x22c58063a50, 0xa5a46644681, 0x13b58066850, 0x22d58063a50, 0x32b58063850, 0x13a58065850, 0x22c58063a50, 0x2ac58063850, 0x15ce8064650,
   0x156306660681, 0x22ce8065650, 0x22ce8065650, 0x162306646681, 0x15ce8064650, 0x22ce8065650, 0x22ce8065650, 0x23468065650, 0x1ac68065850, 0x1ac68065850, 0x13b18065850, 0x2ad18063850,
   0x2ad18063850, 0x2ad18063850, 0x2ad18063850, 0x23458066a50, 0x22c58063a50, 0x22c58063a50, 0x22c58063a50, 0x22c58063a50, 0x23558066a50, 0x13b58066850, 0x22d58063a50, 0x22d58063a50,
   0x32b58063850, 0x1023ae668681, 0x8632d660681, 0x16b03065650, 0x15682e644681, 0x429ae668681, 0x16a43064650, 0x1e443065850, 0x1e443065850, 0x16a43064650, 0x1e503065850, 0x16b03065650,
   0x16b03065650, 0x1e443065850, 0x1e443065850, 0x16a43064650, 0x1ab43066850, 0x1ab43066850, 0x16b43064650, 0x16b43064650, 0x150c6c644681, 0x15063664650, 0x2a063664650, 0x15063664650,
   0x2206b665650, 0x2a063664650, 0x2a063664650, 0x15063664650, 0x32163664650, 0x16163664650, 0x16163664650, 0x221ab665650, 0x151ab664650, 0x2a063664650, 0x3212b665650, 0x32163664650,
   0x16163664650, 0x2a063664650, 0x2a063664650, 0x2205e666a50, 0x2215e666a50, 0x10b5e666850, 0x3212e665650, 0x1a173c64a50, 0x1a173c64a50] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_106 : checkChunk 1 106 2
  [0x8ed43320681, 0xcad45320681, 0x1694b2c4a50, 0x13d4c2c4a50, 0x3294b2c4a50, 0x54cc2c4a50, 0x2e4cc2c4c50, 0x8ed43320681, 0x191ac1960681, 0x159ab2c4c50, 0x139a82ecc50, 0x3215c31ca50,
   0x54ec2c4c50, 0x328cdac4a50, 0x654b2c4a50, 0x3294b2c4a50, 0x3294b2c4a50, 0x86d4b320681, 0x182ac9960681, 0x1398dac4a50, 0x64f52c4a50, 0x328cdac4a50, 0x358d2c4a50, 0x2b58d2c4c50,
   0x86d4b320681, 0xc2d4d320681, 0x1694b2c4a50, 0x558b2c4a50, 0x2a98b2c4c50, 0x654b2c4a50, 0x3294b2c4a50, 0x654b2c4a50, 0x3294b2c4a50, 0x1694b2c4a50, 0x55ab2c4c50, 0x1d5ab304c50,
   0x159ab2c4c50, 0xf2305320681, 0xf2305320681, 0x16a63644650, 0x15c63644650, 0x2ac63644650, 0x545c644a50, 0x2e45c644c50, 0x2a85d644c50, 0xc232d320681, 0xc232d320681, 0x16065664650,
   0x645d644a50, 0x2e45d644c50, 0x5463644650, 0x2e463644650, 0x16a63644650, 0x545c644a50, 0x2e45c644c50, 0x1aa343320681, 0x1aa343320681, 0x159ab644650, 0x159ab644650, 0x3294b744650,
   0x546b644650, 0x3546b644650, 0x3546b644650, 0x3546b644650, 0x655c644a50, 0x3295e644a50, 0x3295e644a50, 0x645d644a50, 0x2e45d644c50, 0x1423ab320681, 0x1423ab320681, 0x1399da44a50,
   0x6475644650, 0x2e475644650, 0x2e475644650, 0x299d644a50, 0x2a99d644c50, 0x645d644a50, 0x2e45d644c50, 0x299d644a50, 0x2a99d644c50, 0x55ab644650, 0x3294b744650, 0x159ab644650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_108 : checkChunk 1 108 2
  [0x18a705320681, 0x18a705320681, 0x16b63644650, 0x16b63644650, 0x32b63644650, 0x5463644650, 0x2e463644650, 0x2ac63644650, 0x18a745320681, 0x18a745320681, 0x159ab644650, 0x159ab644650,
   0x328eea44650, 0x546b644650, 0x3546b644650, 0x3286b644650, 0x655c644a50, 0x3295e644a50, 0x3295e644a50, 0x18270d320681, 0x18270d320681, 0x10da5664650, 0x6465644650, 0x2e465644650,
   0x299d644a50, 0x2a99d644c50, 0x5463644650, 0x2e463644650, 0x546b644650, 0x3546b644650, 0x6563644650, 0x32b63644650, 0x16b63644650, 0x55ab644650, 0x1a9aba44c50, 0x159ab644650,
   0x655c644a50, 0x3295e644a50, 0x55ab644650, 0x2a8f5c44650, 0x2a8f5c44650, 0x55ab644650, 0x2a8f5c44650, 0x2a8f5c44650, 0x3354c2c4a50, 0x6563644650, 0x32b63644650, 0x32b63644650,
   0x6563644650, 0x32b63644650, 0x32b63644650, 0x335662c4a50, 0x299d644a50, 0x2a99d644c50, 0x2da5644650, 0x2ada5644650, 0x2da5644650, 0x2ada5644650, 0x2ada5644650, 0x55ab644650,
   0x1a973c44a50, 0x6563644650, 0x32b63644650, 0x655c644a50, 0x3215c66ca50, 0x55ac644650, 0x1a973c44a50, 0x55ac644650, 0x1a973c44a50, 0x1a973c44a50, 0x194645660681, 0x10c6362c650,
   0xf2345860681, 0x1694862c650, 0x2a98862c650, 0x2846362c650, 0x10c6362c650, 0x2846362c650, 0x10c6362c650, 0x2858b62c650, 0x1098b62c650, 0x2b59822cc50, 0x1aa343860681, 0x168c822c650,
   0x2e4c822c650, 0x2e4c822c650, 0x195a43860681, 0x1395822ca50, 0x2b59822cc50, 0x2b59822cc50, 0x2e4c822c650, 0x1422eb860681, 0x1094b22c650, 0x1858b22ca50, 0x1858b22ca50, 0x185a322ca50,
   0x1423ab860681, 0x1094b22c650, 0x1858b22ca50, 0x1858b22ca50, 0x1854b22ca50, 0x1854b22ca50, 0x1094b22c650, 0x1854b22ca50, 0x1094b22c650, 0x185ab22cc50, 0x109ab22c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_110 : checkChunk 1 110 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_112 : checkChunk 1 112 2
  [0x194645660681, 0x16858a1ca50, 0x32858a1ca50, 0x16858a1ca50, 0x194645660681, 0x10b8ca1c650, 0x328c8a1c650, 0x168c8a1c650, 0x328c8a1c650, 0x1a988a1ca50, 0x18266d660681, 0x10c65a1c650,
   0x18465a1ca50, 0x10c65a1c650, 0x18266d660681, 0x1085da1ca50, 0x3045da1ca50, 0x1085da1ca50, 0x304cda1c650, 0x1858da1ca50, 0x18474a1ca50, 0x10c6ca1c650, 0x3045ca1ca50, 0x10c5ca1ca50,
   0x1858ca1ca50, 0x10b8ca1c650, 0x3295821ca50, 0x2e4c821c650, 0x158c821c650, 0x1e54821ca50, 0x1e54821ca50, 0x2e4c821c650, 0x3295821ca50, 0x1695821ca50, 0x3295821ca50, 0x3295821ca50,
   0x284cd21c650, 0x108cd21c650, 0x1858d21ca50, 0x1858d21ca50, 0x2859d21cc50, 0x284cd21c650, 0x2859d21cc50, 0x1099d21ca50, 0x2859d21cc50, 0x2859d21cc50, 0x284cc21c650, 0x10acc21c650,
   0x1854c21ca50, 0x1854c21ca50, 0x3055c21ca50, 0x284cc21c650, 0x10acc21c650, 0x1854c21ca50, 0x1854c21ca50, 0x284cc21c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_114 : checkChunk 1 114 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_116 : checkChunk 1 116 2
  [0xa6a41744681, 0xd6a41b04681, 0x32a43645850, 0x14a43645850, 0x156641704681, 0x32a43645850, 0x2ac43646850, 0xa1d41744681, 0xd1d41d04681, 0x3266c645850, 0x14c6b645850, 0x191741704681,
   0x3266c645850, 0x3266c645850, 0x14d4b746850, 0xd6a41b04681, 0x32a5c645850, 0x2ac5c646850, 0x2a70d786850, 0x2a70d786850, 0x172609704681, 0x14645645850, 0x14675645850, 0x2a675646850,
   0x2a70d786850, 0xf2a09b04681, 0xb5a09704681, 0x14a43645850, 0x2c443646850, 0x14a43645850, 0xa0d49744681, 0x14c6b645850, 0x3206b665850, 0x3206b665850, 0x14c6b645850, 0x3206b665850,
   0x3206b665850, 0x14d4b746850, 0x2a073666850, 0x14d4b746850, 0xae841704681, 0xd6841b04681, 0x32ac42c5850, 0x162641744681, 0x14cc52c5850, 0x2acc42c6850, 0x2acc42c6850, 0x13d5c346850,
   0x32b5821b850, 0x14ccd2c5850, 0xd6841b04681, 0x32acc2c5850, 0x2accc2c6850, 0x2c4cd2c6850, 0x2accc2c6850, 0x2accc2c6850, 0x794a6e023409, 0xb1829704681, 0x151629704681, 0x151629704681,
   0x14cc52c5850, 0x13d9d345850, 0x2ad9d21b850, 0x14ccd2c5850, 0xd0869b04681, 0x326cd345850, 0x2accd2c6850, 0x2c4cd2c6850, 0x2accd2c6850, 0x2accd2c6850, 0xea809b04681, 0xb5809704681,
   0x16b032c3850, 0x1e503345850, 0x1e503345850, 0x16b032c3850, 0x15d2b2c3850, 0x15d0b2c3850, 0x1ad0b345850, 0x2ad0b2c3850, 0x14cc52c5850, 0xd6841b04681, 0x32ac42c5850, 0x2acc42c6850,
   0x1a2a41744681, 0x13b442c6850, 0x1ad43346850, 0x1ad43346850, 0x2c4c52c6850, 0x2acc42c6850, 0x2acc42c6850, 0x13d5c346850, 0x32b5821b850, 0x2ad1821b850, 0x13d1d345850, 0x1518c1d04681,
   0x32b1821b850, 0x2ad1821b850, 0x1a1ac1b84681, 0x13d5c346850, 0x32b5821b850, 0x32b5821b850, 0x2b51d386850, 0x2ad1821b850, 0x2ad1821b850, 0x2accc2c6850, 0x2accc2c6850, 0x1c54b346850,
   0x1ad4b346850, 0x1ad4b346850, 0xea809b04681, 0x14cc52c5850, 0x2c4c52c6850, 0x2c4c52c6850, 0x13d1d345850, 0x2ad1d21b850, 0x2b51d386850, 0x2accd2c6850, 0xd1829b04681, 0x16b032c3850,
   0xd1c29b04681, 0x151c29704681, 0x14b432c3850, 0x1e503345850, 0x1e503345850, 0x14dab2c3850, 0x1adab225850, 0x1ad2b225850, 0x1ad0b345850, 0x1ad0b345850, 0x1c54b346850, 0x1ad4b346850,
   0x1ad4b346850, 0x1e503345850, 0x16b032c3850, 0x1c543346850, 0x1c543346850, 0x14b432c3850, 0x14dab2c3850, 0x15d2b2c3850, 0x1ad2b225850, 0x3212b2e3850, 0x1c5ab385850, 0x14dab2c3850,
   0x13d0d2c5850, 0x18a8c5304681, 0x32b0b2c3850, 0x2ad0b2c3850, 0x2accc2c6850, 0x13d282e5850, 0x18a943304681, 0x3212b2e3850, 0x3212b2e3850, 0x13dac2c5850, 0x3215c35b850, 0x320ee2e5850,
   0x2ad0b2c3850, 0x2ad0b2c3850, 0x32b4b2c3850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_118 : checkChunk 1 118 2
  [0x14c6b645850, 0xd6344344681, 0x3266c645850, 0x3266c645850, 0x14dab645850, 0x18a744344681, 0x32b5c843850, 0x32b5c843850, 0x3266c645850, 0x3266c645850, 0x2ac5c646850, 0x2ac5c646850,
   0x32b5c843850, 0x32b5c843850, 0x14d9da43850, 0x3206bae3850, 0x32a5ca43850, 0x32b1ea43850, 0x32b1ea43850, 0x3454b2c3850, 0x32b4b2c3850, 0x32b4b2c3850, 0x2ac5c646850, 0x32b5c843850,
   0x2a735646850, 0x2a735646850, 0x2c473646850, 0x2a674646850, 0x2a674646850, 0x2b4748c6850, 0x32b5c843850, 0x32b5c843850, 0x656320a23409, 0x656320a23409, 0xb5a44644681, 0xb5a44644681,
   0xd6a44a44681, 0x3266862d850, 0x1aa644644681, 0x172644644681, 0x1466862d850, 0x1466862d850, 0x3266862d850, 0x195a44644681, 0xf2a44a44681, 0x1478862d850, 0x1478862d850, 0xd6a44a44681,
   0x3205c66d850, 0x2ac5862e850, 0x3270862d850, 0x2a70862e850, 0x2a70862e850, 0xd6c2ca44681, 0x56c2c644681, 0x10c6b62d850, 0x2847362e850, 0x10c6b62d850, 0xd0c6ca44681, 0x86c6c66c681,
   0x10c6b62d850, 0x3046b62d850, 0x10c6b62d850, 0x2847362e850, 0x10d8b62d850, 0x1a2a43a44681, 0x1a2a43a44681, 0x14d9822b850, 0x13d9822d850, 0x2ad9822b850, 0x2e51822b850, 0x2e51822b850,
   0x1aa843a44681, 0x172843c44681, 0x13d1822d850, 0x13d1822d850, 0x2ad1822b850, 0x1a2a43a44681, 0x1a2a43a44681, 0x1a2a43a44681, 0x14d9822b850, 0x1a2a43a44681, 0x13d9822d850, 0x2ad9822b850,
   0x2ad9822b850, 0x2e51822b850, 0x2e51822b850, 0x2e51822b850, 0x2b51822e850, 0x344c822d850, 0x2c4c822e850, 0x2a6c822e850, 0x2c58822b850, 0x1c58822d850, 0x1c58822d850, 0x1c58822d850,
   0x1ad8822d850, 0x1ad8822d850, 0x16222bc44681, 0x10d0b22b850, 0x162c2bc44681, 0x62c2ba44681, 0x10d8b22b850, 0x1850b22d850, 0x1850b22d850, 0x150c6bc44681, 0x10dab22b850, 0x1852b22d850,
   0x1850b22d850, 0x1858b22d850, 0x1858b22d850, 0x1850b22d850, 0x10d0b22b850, 0x1858b22d850, 0x1858b22d850, 0x10d8b22b850, 0x185ab22d850, 0x10dab22b850, 0x1852b22d850, 0x10d2b22b850,
   0x185ab22d850, 0x185ab22d850, 0x10dab22b850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_120 : checkChunk 1 120 2
  [0xa62c3a44681, 0xd6224a44681, 0xad280eb850, 0x62ac3a44681, 0xd6a44a44681, 0x3206b0eb850, 0x13c680ed850, 0x2ac430eb850, 0x13d080ed850, 0xd6846a44681, 0x3210b0eb850, 0x2ad080eb850,
   0x13d880ed850, 0xd6a44a44681, 0x13d880ed850, 0x2ad880eb850, 0x2acc80ee850, 0x1414b0eb850, 0x2a10b0eb850, 0x2a10b0eb850, 0x146e806d850, 0x156224644681, 0x326e806d850, 0x2a6f006e850,
   0x62b86644681, 0x13c5806d850, 0x195a44644681, 0x55b84644681, 0x1ac6806d850, 0x1ac6806d850, 0x1ac6806d850, 0x162386644681, 0x146e806d850, 0x2a6f006e850, 0x2a6f006e850, 0x2b45806e850,
   0x1ac6806d850, 0x1ac6806d850, 0x13c5806d850, 0x195a44644681, 0x3205c06b850, 0x2ac5806b850, 0x13d5806e850, 0x3215c06b850, 0x2ac5806b850, 0x2ad1806b850, 0x2ad1806b850, 0x2b45806e850,
   0x2ac5806b850, 0x2ac5806b850, 0x2ac5806b850, 0x2ac5806b850, 0x3455806b850, 0x3215c06b850, 0x3215c06b850, 0x1406b06b850, 0x1a06b06d850, 0x1c07306d850, 0x1a07306d850, 0x1a07306d850,
   0x1406b06b850, 0x1a06b06d850, 0x3206b06b850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_122 : checkChunk 1 122 2
  [0x195a44644681, 0xf2a44a44681, 0xb5a44644681, 0x16a5881b850, 0xb5a44644681, 0x15c5881b850, 0x2ac5881b850, 0x2ac5881b850, 0x1aa644644681, 0x172644644681, 0x16a5881b850, 0x15c5881b850,
   0x156644644681, 0x32a5881b850, 0x2ac5881b850, 0x3545881b850, 0x2e45881b850, 0x16a5881b850, 0x15c5881b850, 0x2ac5881b850, 0x2ac5881b850, 0x1aa2c4a44681, 0x1722c4c44681, 0x16b4881b850,
   0x16b4881b850, 0x1ab4881e850, 0x32ac881d850, 0x2acc881e850, 0x2acc881e850, 0x32b4881b850, 0x1ab4881e850, 0x16b4881b850, 0x16b4881b850, 0x1ab4881e850, 0x32b4881b850, 0x32b4881b850,
   0x1ab4881e850, 0x1ab4881e850, 0x1ab4881e850, 0x17262c644681, 0x10c5d81b850, 0x1847581d850, 0x10c5d81b850, 0x15066c644681, 0x10c5d81b850, 0x2845d81b850, 0x10c5d81b850, 0x284cd81e850,
   0x1858d81d850, 0x1846c81d850, 0x10a5c81b850, 0x10a5c81b850, 0x1846c81d850, 0x10a5c81b850, 0x2845c81b850, 0x10a5c81b850, 0x10a5c81b850, 0x2845c81b850, 0x10a5c81b850, 0x1854c81e850,
   0x10b4c81b850, 0x1a2645644681, 0x1a2645644681, 0x14b5821b850, 0x14b5821b850, 0x32b5821b850, 0x3551821b850, 0x2e51821b850, 0x16b1821b850, 0x15d1821b850, 0xa52c5c44681, 0xe2345c44681,
   0x14ac821d850, 0x14ac821d850, 0x2acc821e850, 0x344c821d850, 0x2c4c821e850, 0x2c4c821e850, 0x2c4c821e850, 0x344c821d850, 0x2c4c821e850, 0x14ac821d850, 0x14ac821d850, 0x2acc821e850,
   0x2acc821e850, 0x3454821b850, 0x1c54821e850, 0x1c54821e850, 0x1c54821e850, 0x1ab4821e850, 0x1ab4821e850, 0xe2235c44681, 0xa5235644681, 0x10ccd21d850, 0x1a2635644681, 0x62635644681,
   0x10d8d21b850, 0x284cd21e850, 0x284cd21e850, 0x10ccd21d850, 0x190675644681, 0x10d9d21b850, 0x2851d21b850, 0x10d1d21b850, 0xd0375c44681, 0x10ccd21d850, 0x284cd21e850, 0x284cd21e850,
   0x284cd21e850, 0x10ccd21d850, 0x1858d21d850, 0x1858d21d850, 0x284cc21e850, 0x10acc21d850, 0x10acc21d850, 0x1854c21e850, 0x1854c21e850, 0x10b4c21b850, 0x3055c21b850, 0x10b5c21b850,
   0x284cc21e850, 0x10acc21d850, 0x3455821b850, 0x3455821b850, 0x14b5821b850, 0x14b5821b850, 0x3455821b850, 0x3455821b850, 0x32b5821b850, 0x344c821d850, 0x2c4c821e850, 0x2acc821e850,
   0x3454821b850, 0x1c54821e850, 0x1c54821e850, 0x1c54821e850, 0x3551821b850, 0x2e51821b850, 0x16b1821b850, 0x15d1821b850, 0x2ad1821b850, 0x2ad1821b850, 0x3455821b850, 0x3455821b850,
   0x3455821b850, 0x14b5821b850, 0x3455821b850, 0x14b5821b850, 0x3455821b850, 0x3455821b850, 0x3455821b850, 0x3455821b850, 0x32b5821b850, 0x32b5821b850, 0x284cd21e850, 0x10ccd21d850,
   0x1858d21d850, 0x1858d21d850, 0x2859d21b850, 0x284cd21e850, 0x2851d21b850, 0x10d1d21b850, 0x2859d21b850, 0x2859d21b850, 0x284cc21e850, 0x10acc21d850, 0x1854c21e850, 0x1854c21e850,
   0x10b4c21b850, 0x1854c21e850, 0x1854c21e850, 0x3055c21b850, 0x10b5c21b850, 0x3055c21b850, 0x284cc21e850, 0x1854c21e850, 0x1854c21e850, 0xa62c3a44681, 0xc4f015d850, 0xd6224a44681,
   0xd6224a44681, 0xacc415d850, 0x320cc15d850, 0xacc415d850, 0xa62c3a44681, 0x14c5815b850, 0x1ac4415d850, 0x3205c15b850, 0x14c5815b850, 0x190664a44681, 0x1ac4415d850, 0x1ac4415d850,
   0x14c5815b850, 0x1ac4415d850, 0x3205c15b850, 0x14cc815d850, 0x1902e3a44681, 0x320cc15d850, 0x320cc15d850, 0x14d4815b850, 0x1ad4815e850, 0x320cc15d850, 0x14cc815d850, 0x320cc15d850,
   0x320cc15d850, 0x320cc15d850, 0x320cc15d850, 0x14d4815b850, 0x1ad4815e850, 0x3214c15b850, 0x1ad4815e850, 0x1ad4815e850, 0x1418d15b850, 0x1a10d15d850, 0x1418d15b850, 0x1a10d15d850,
   0x3210d15b850, 0x1518c15b850, 0x1a18c15d850, 0x1a18c15d850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_124 : checkChunk 1 124 2
  [0x14ce805d850, 0x2acc405e850, 0x2acc405e850, 0x2acc405e850, 0x2acc405e850, 0x1c46805d850, 0x14a5805b850, 0x1ac6805d850, 0x1ac6805d850, 0x2ac5805b850, 0x1c46805d850, 0x1ac6805d850,
   0x1ac6805d850, 0x1ac6805d850, 0x1ac6805d850, 0x2c4f005e850, 0x14ce805d850, 0x2acc405e850, 0x2acc405e850, 0x2acc405e850, 0x14a5805b850, 0x2ac5805b850, 0x2ac5805b850, 0x2ac5805b850,
   0x2ac5805b850, 0x15d1805b850, 0x2ad1805b850, 0x2ad1805b850, 0x320ec05d850, 0x320ec05d850, 0x1c46805d850, 0x1ac6805d850, 0x1ac6805d850, 0x344e805d850, 0x320ec05d850, 0x320ec05d850,
   0x1405d05b850, 0x2a05d05b850, 0x2a05d05b850, 0x1c07505d850, 0x1a07505d850, 0x1a07505d850, 0x1505c05b850, 0x2a05c05b850, 0x2a05c05b850, 0x1d06c05e850, 0x1a06c05d850, 0x1a06c05d850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_126 : checkChunk 1 126 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_128 : checkChunk 1 128 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_130 : checkChunk 1 130 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_132 : checkChunk 1 132 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_134 : checkChunk 1 134 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_136 : checkChunk 1 136 2
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_1_138 : checkChunk 1 138 1
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_1  : ∀ bs ∈ enumerate 1 (outerLines 1) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 1 6 (outerLines 1) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 1).length = 139 := by decide +kernel
  exact (range_join (left := 70) (right := 69)
      (range_join (left := 34) (right := 36)
      (range_join (left := 16) (right := 18)
      (range_join (left := 8) (right := 8)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_0)
      (range_checked checked_1_2))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_4)
      (range_checked checked_1_6)))
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_8)
      (range_checked checked_1_10))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_12)
      (range_checked checked_1_14))))
      (range_join (left := 8) (right := 10)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_16)
      (range_checked checked_1_18))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_20)
      (range_checked checked_1_22)))
      (range_join (left := 4) (right := 6)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_24)
      (range_checked checked_1_26))
      (range_join (left := 2) (right := 4)
      (range_checked checked_1_28)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_30)
      (range_checked checked_1_32))))))
      (range_join (left := 18) (right := 18)
      (range_join (left := 8) (right := 10)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_34)
      (range_checked checked_1_36))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_38)
      (range_checked checked_1_40)))
      (range_join (left := 4) (right := 6)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_42)
      (range_checked checked_1_44))
      (range_join (left := 2) (right := 4)
      (range_checked checked_1_46)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_48)
      (range_checked checked_1_50)))))
      (range_join (left := 8) (right := 10)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_52)
      (range_checked checked_1_54))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_56)
      (range_checked checked_1_58)))
      (range_join (left := 4) (right := 6)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_60)
      (range_checked checked_1_62))
      (range_join (left := 2) (right := 4)
      (range_checked checked_1_64)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_66)
      (range_checked checked_1_68)))))))
      (range_join (left := 34) (right := 35)
      (range_join (left := 16) (right := 18)
      (range_join (left := 8) (right := 8)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_70)
      (range_checked checked_1_72))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_74)
      (range_checked checked_1_76)))
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_78)
      (range_checked checked_1_80))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_82)
      (range_checked checked_1_84))))
      (range_join (left := 8) (right := 10)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_86)
      (range_checked checked_1_88))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_90)
      (range_checked checked_1_92)))
      (range_join (left := 4) (right := 6)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_94)
      (range_checked checked_1_96))
      (range_join (left := 2) (right := 4)
      (range_checked checked_1_98)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_100)
      (range_checked checked_1_102))))))
      (range_join (left := 18) (right := 17)
      (range_join (left := 8) (right := 10)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_104)
      (range_checked checked_1_106))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_108)
      (range_checked checked_1_110)))
      (range_join (left := 4) (right := 6)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_112)
      (range_checked checked_1_114))
      (range_join (left := 2) (right := 4)
      (range_checked checked_1_116)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_118)
      (range_checked checked_1_120)))))
      (range_join (left := 8) (right := 9)
      (range_join (left := 4) (right := 4)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_122)
      (range_checked checked_1_124))
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_126)
      (range_checked checked_1_128)))
      (range_join (left := 4) (right := 5)
      (range_join (left := 2) (right := 2)
      (range_checked checked_1_130)
      (range_checked checked_1_132))
      (range_join (left := 2) (right := 3)
      (range_checked checked_1_134)
      (range_join (left := 2) (right := 1)
      (range_checked checked_1_136)
      (range_checked checked_1_138))))))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 1).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_0 : checkChunk 2 0 12
  [0x22e1118409, 0x23190e0409, 0x118e8702049, 0x23190e0409, 0x285c0e8409, 0x50b85d081, 0xcb588c2049, 0x2363118409, 0x153188c2049, 0x2b0b158409, 0x2b0b158409, 0x56170b081,
   0x284b118409, 0x509763081, 0x4c9764081, 0x2d4742850, 0x5296cd081, 0x2b0b760409, 0x5616cc081, 0x28cd728409, 0x5198cd081, 0x5496e4081, 0x6a7108c8, 0x28cc768409,
   0x5198cd081, 0x5498ec081, 0x5a8d0b08, 0x2b21770409, 0x5642ee081, 0x4642ed081, 0x5c8d0a88, 0x2d61728409, 0x5ac2e5081, 0x46c2e5081, 0x5a8d0b08, 0x55c2e6081,
   0x6a8d0708, 0x5a8d0b08, 0x119286c2049, 0x23210d8409, 0x2a650d8409, 0x54ca5b081, 0x142e0742049, 0x284c0d8409, 0x284c0d8409, 0x50995b081, 0x142e0742049, 0x2b0d0d8409,
   0x2b0d0d8409, 0x561b1b081, 0x284c0d8409, 0x50995b081, 0x4c995c081, 0x546028c8, 0x4cd85c081, 0x55b1a8c8, 0x2d298d8409, 0x50d85b081, 0x4cd85c081, 0x7551a8c8,
   0x50d85b081, 0x6351ad48, 0x2351ad48, 0x2d698d8409, 0x56425b081, 0x4e425d081, 0x55b1a8c8, 0x5ac25b081, 0x53b1a948, 0x13b1a948, 0x56325c081, 0x6551aac8,
   0x56325c081, 0x7551a8c8, 0x2551aac8, 0x52b25d081, 0x6351ad48, 0x52b25d081, 0x6b51a948, 0x2351ad48, 0x2351ad48, 0x2b51a948] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_12 : checkChunk 2 12 12
  [0x6c8984c8, 0x56425b081, 0x6b898508, 0x55c263081, 0x6c8984c8, 0x54ca5b081, 0x6a9584c8, 0x729584c8, 0x59d86b081, 0x6c8d8548, 0x58d85b081, 0x6a8d8508,
   0x728d8508, 0x56466b081, 0x73b18548, 0x54c663081, 0x72b184c8, 0x62b184c8, 0x5a525b081, 0x63a98508, 0x63a98508, 0x51d263081, 0x74a984c8, 0x74a984c8,
   0x51d263081, 0x63a98508, 0x63a98508, 0x63a98508, 0x54c663081, 0x5ad63508, 0x1ad63508, 0x51d263081, 0x756a3508, 0x356a3508, 0x51d263081, 0x756a3508,
   0x356a3508, 0x2c6a3548] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_24 : checkChunk 2 24 12
  [0x46d90b081, 0x5ab23548, 0x1ab23548, 0x5a990b081, 0x6a723548, 0x32723548, 0x55990b081, 0x6a723548, 0x32723548, 0x2a723548, 0x466b0b081, 0x5caa3548,
   0x1daa3508, 0x561b0b081, 0x6c6a3548, 0x346a3548, 0x559b0b081, 0x756a3508, 0x356a3508, 0x2c6a3548, 0x46570b081, 0x5caa3548, 0x1caa3548, 0x46d70b081,
   0x5daa3508, 0x1daa3508, 0x1caa3548, 0x2c6a3548, 0x2c6a3548, 0x356a3508, 0x356a3508, 0x2c6a3548, 0x2c6a3548, 0x2a4c803409, 0x561108681, 0x2b0d803409,
   0x561108681, 0x4c9128681, 0x548d8a88, 0x2729803409, 0x4e5328681, 0x465328681, 0x6c4d8888, 0x4ed330681, 0x654d8a88, 0x654d8a88, 0x2321603409, 0x54c060681,
   0x2a65603409, 0x564068681, 0x4cc060681, 0x548d8a88, 0x284c603409, 0x54c060681, 0x4cc060681, 0x6c4d8888, 0x284c603409, 0x564068681, 0x4e4068681, 0x6c4d8888,
   0x2b0d603409, 0x54c060681, 0x4cc060681, 0x6c4d8888, 0x54c060681, 0x63518a88, 0x63518a88, 0x4cd868681, 0x55b18888, 0x2d61603409, 0x50d868681, 0x4cd868681,
   0x75518888, 0x50d868681, 0x63518a88, 0x63518a88, 0x2b21603409, 0x564268681, 0x4e4268681, 0x55b18888, 0x5ac260681, 0x53b18888, 0x53b18888, 0x563268681,
   0x65518a88, 0x563268681, 0x75518888, 0x65518a88, 0x52b260681, 0x63518a88, 0x52b260681, 0x6b518888, 0x63518a88, 0x63518a88, 0x6b518888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_36 : checkChunk 2 36 12
  [0x11b0381a049, 0x2221703409, 0x2221703409, 0x4640c8681, 0x142c581a049, 0x280d703409, 0x280d703409, 0x463108681, 0x280d703409, 0x5290c8681, 0x260db03409, 0x4e1108681,
   0x4e1108681, 0x5c403888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_48 : checkChunk 2 48 12
  [0x1a994c681, 0x2356c688, 0x2356c688, 0x33954688, 0x1a994c681, 0x23d54688, 0x23d54688, 0x66b4c681, 0x358d4688, 0x2e8d4688, 0x358d4688, 0x358d4688,
   0x2e8d4688, 0x2e8d4688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_60 : checkChunk 2 60 12
  [0x2356c688, 0x1a9d4c681, 0x2356c688, 0x3356c688, 0x76b4c681, 0x254ec688, 0x16cec688, 0x354ec688, 0x354ec688, 0x168ec688, 0x168ec688, 0x176acc681,
   0x33954688, 0x2b954688, 0x176acc681, 0x23d54688, 0x23d54688, 0x2b954688, 0x2b954688, 0x2b954688, 0x2b954688, 0x176acc681, 0x358d4688, 0x2e8d4688,
   0x176acc681, 0x25ad4688, 0x26ad4688, 0x358d4688, 0x358d4688, 0x2e8d4688, 0x2e8d4688, 0x358d4688, 0x358d4688, 0x358d4688, 0x358d4688, 0x25ad4688,
   0x25ad4688, 0x25ad4688, 0x25ad4688, 0x384d128409, 0x50885b081, 0x384d128409, 0x52974b081, 0x28cd118409, 0x58ce118409, 0x51994b081, 0x4c995c081, 0x8c9b9d081,
   0x993288d0, 0x21d58ac2049, 0x27290e0409, 0x3369120409, 0x46031b081, 0x27610e8409, 0x67610e8409, 0x4ec25d081, 0x46c35b081, 0x66c3a5081, 0x8d858ad0, 0x55c263081,
   0xd5c263081, 0xab858310, 0x8b868710, 0x14b870710] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_72 : checkChunk 2 72 12
  [0xae425e081, 0x9c8c8a50, 0x55c263081, 0xd5c263081, 0xab948650, 0x4cca5d081, 0xaccc5e081, 0x99948ad0, 0x99948ad0, 0x159988cd0, 0x4cc665081, 0xacc666081,
   0x998c8b10, 0x998c8b10, 0x1598c8d10, 0x51b265081, 0xb1b266081, 0xa3648b10, 0xa3648b10, 0x163648d10, 0x52b25d081, 0xd2b25d081, 0xa5648ad0, 0xa5648ad0,
   0x1a5648ad0, 0xa3648b10, 0x163648d10, 0x284c0d8409, 0x584c0d8409, 0x45b94c081, 0x463b4c081, 0xa63d8c081, 0x8c6018d0, 0x284c0d8409, 0x584c0d8409, 0x4e174c081,
   0x4e174c081, 0x8e978d081, 0x9c2018d0, 0x2b0d0d8409, 0x6b0d0d8409, 0x4e174c081, 0x4e174c081, 0xae178c081, 0x9c2018d0, 0x51994b081, 0xb1998b081, 0xa3201710,
   0xa3201710, 0x163201710, 0xb761b10, 0x559b0b081, 0x33361710, 0x2b361710, 0x46d70b081, 0xdae1710, 0xcae1750, 0x1d2e1b10, 0x352e1710, 0x1c2e1d50,
   0x2c2e1750, 0x1746602d0, 0xb3660310, 0x173660310, 0xb17202d0, 0x1717202d0, 0xb17202d0, 0x1717202d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_84 : checkChunk 2 84 12
  [0x99ae0310, 0x99ae0310, 0xb3660310, 0xb56602d0, 0xab660310, 0xb56602d0, 0xac6602d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_96 : checkChunk 2 96 12
  [0x4cc060681, 0xacc060681, 0xac2d8850, 0x4cc060681, 0xacc060681, 0xac2d8850, 0xa3318a50, 0x163318c50, 0x52b260681, 0xa3318a50, 0xab318850, 0x4cc060681,
   0xacc060681, 0xab708850, 0x4e4068681, 0xae4070681, 0xac748850, 0xa3708a50, 0x163708c50, 0x50b060681, 0xb0b060681, 0xa3708a50, 0xa3708a50, 0x163708c50,
   0x563068681, 0xd63068681, 0xac748850, 0xb4748850, 0x174788850, 0x50b060681, 0xb0b060681, 0xa5708a50, 0xa5708a50, 0x1a5708a50, 0xa3708a50, 0x163708c50,
   0xa3708a50, 0x50b868681, 0xa5708a50, 0xa3708a50, 0x4e4268681, 0x9c8c8a50, 0xac8c8650, 0x9c8c8a50, 0xac8c8650, 0x9e8c8a50, 0xae8c8650, 0x2a0d703409,
   0x6a0d703409, 0x5290c8681, 0x4e1108681, 0x8e9148681, 0x8b604850, 0x280d703409, 0x580e703409, 0x4640c8681, 0x4640c8681, 0xa640c8681, 0x9d204850, 0x5290c8681,
   0xb310c8681, 0x9d204850, 0x5290c8681, 0xb310c8681, 0xab204650, 0x9d204850, 0x15e204850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_108 : checkChunk 2 108 12
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_120 : checkChunk 2 120 12
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_2_132 : checkChunk 2 132 7
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_2  : ∀ bs ∈ enumerate 2 (outerLines 2) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 2 6 (outerLines 2) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 2).length = 139 := by decide +kernel
  exact (range_join (left := 72) (right := 67)
      (range_join (left := 36) (right := 36)
      (range_join (left := 12) (right := 24)
      (range_checked checked_2_0)
      (range_join (left := 12) (right := 12)
      (range_checked checked_2_12)
      (range_checked checked_2_24)))
      (range_join (left := 12) (right := 24)
      (range_checked checked_2_36)
      (range_join (left := 12) (right := 12)
      (range_checked checked_2_48)
      (range_checked checked_2_60))))
      (range_join (left := 36) (right := 31)
      (range_join (left := 12) (right := 24)
      (range_checked checked_2_72)
      (range_join (left := 12) (right := 12)
      (range_checked checked_2_84)
      (range_checked checked_2_96)))
      (range_join (left := 12) (right := 19)
      (range_checked checked_2_108)
      (range_join (left := 12) (right := 7)
      (range_checked checked_2_120)
      (range_checked checked_2_132)))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 2).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_3_0 : checkChunk 3 0 16
  [0x42e8409, 0xb0b081] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_3_16 : checkChunk 3 16 16
  [0x1ac688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_3  : ∀ bs ∈ enumerate 3 (outerLines 3) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 3 6 (outerLines 3) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 3).length = 32 := by decide +kernel
  exact (range_join (left := 16) (right := 16)
      (range_checked checked_3_0)
      (range_checked checked_3_16))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 3).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_0 : checkChunk 4 0 6
  [0x5e953910049, 0x53b04702049, 0x116608e0409, 0x557046c2049, 0x667546d0049, 0x11ae08d8409, 0x252e2ada009, 0x222e0ad8409, 0x545cd0b081, 0x83569c680249, 0x758d38d0049, 0x14ccd38d0049,
   0x15318718409, 0x14e8d38d0049, 0x11858718409, 0x14e8d38d0049, 0x14a58758409, 0x11858718409, 0x220bae3081, 0x11858718409, 0x2d0bacb081, 0x15858718409, 0x2b0bccb081, 0x230bae3081,
   0x32a3d44450, 0x547370c081, 0x546378c081, 0x2b0b70e081, 0xc63aa0688, 0x2d4c70c081, 0x66c6a8888, 0x6561664081, 0x66c6a8888, 0x6561664081, 0x66c6a8888, 0xc6c698688,
   0x11858718409, 0x22358718409, 0x54638cb081, 0x15059718409, 0x22a58718409, 0x13c68720409, 0x220bae3081, 0x13868728409, 0x230bae3081, 0x550bccb081, 0x270dccd081, 0xc54718688,
   0x16360758409, 0x11a60758409, 0x13a60760409, 0x220c8eb081, 0x2d4c8cb081, 0x274cccc081, 0x855958688, 0x728eb8d0049, 0xa948718409, 0x2a988718409, 0x1529ae3081, 0x2ad08718409,
   0x1421ae3081, 0x2ad08718409, 0x1421ae3081, 0x2ad08718409, 0x1421ae3081, 0x54212e3081, 0xc44698688, 0x32b08718409, 0x1561ce3081, 0x32b08718409, 0x1561ce3081, 0x65612e3081,
   0xc54718688, 0x54e12e4081, 0x354718688, 0x54e12e4081, 0x314758688, 0x54e12e4081, 0xc54718688, 0xa54718688, 0xc55918688, 0xc55918688, 0x550b2e3081, 0xc54718688,
   0x354718688, 0xc54718688, 0x65612e3081, 0xc55918688, 0x54e12e4081, 0x355918688, 0xc55918688, 0x65292e3081, 0xc55918688, 0xc55918688, 0x355918688, 0xc55918688,
   0x7272c6d0049, 0x10bd15750049, 0x152e08d8409, 0x669556d0049, 0x11d28ad8409, 0x14328ad8409, 0x3465a5c081, 0x10d7156d0049, 0x11a608d8409, 0x10d7156d0049, 0x14c688d8409, 0x11a608d8409,
   0x220cb1b081, 0x118688d8409, 0x158708d8409, 0x230db1b081, 0x118688d8409, 0x2d0d31b081, 0x158708d8409, 0x2b0e31b081, 0x230db1b081, 0x853143688, 0x10d7156d0049, 0x757146d0049,
   0xa8c88d8409, 0x7272c6d0049, 0xa8c88d8409, 0x158c88d8409, 0x1a9488e8409, 0x1519b1b081, 0x6eb146d0049, 0xab08ad8409, 0x1ab08ae0409, 0x156195b081, 0x14b08ad8409, 0x1ab08ae0409,
   0x142195b081, 0x1ab08ae0409, 0x156195b081, 0x2ce1a5c081, 0x54e1c5c081, 0x215903688, 0x654103a88, 0x551931b081, 0x551931b081, 0xc53103688, 0x350d31d081, 0x654103a88,
   0x44cc35d081, 0x654103a88, 0xa54103688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_6 : checkChunk 4 6 6
  [0x118688d8409, 0x231da5b081, 0x2a2e08d8409, 0x22eca5c081, 0x152e08d8409, 0x285da5b081, 0x445ca5b081, 0x655023888, 0x22e5a5c081, 0x2865a5b081, 0x655023888, 0x2961c5b081,
   0x236685b081, 0x655023888, 0x2a6608e0409, 0x22e5a5c081, 0x22e5a5c081, 0xc5d023888, 0x2865a5b081, 0x655023888, 0x546585b081, 0x655023888, 0xc55023688, 0xa8c88d8409,
   0x158c88d8409, 0x2a5c85b081, 0xa9488d8409, 0x222c85b081, 0x2a6c85b081, 0x656a23888, 0x159488d8409, 0x222c85b081, 0x329488d8409, 0x222c85b081, 0x222c85b081, 0x656a23888,
   0x23ac85b081, 0x23ac85b081, 0x656a23888, 0x2a6c85b081, 0x316a23688, 0x446ca5b081, 0x656a23888, 0xa56a23688, 0x158c88d8409, 0x2d19a5b081, 0x157488e0409, 0x157488e0409,
   0x2ce1a5c081, 0x2ce1a5c081, 0x2ce1a5c081, 0x350823688, 0x159488d8409, 0x2a2185b081, 0x159488d8409, 0x2821a5b081, 0x542185b081, 0x655823888, 0x157488e0409, 0x2ce1a5c081,
   0x54e1c5c081, 0xc5d823888, 0x2ce1a5c081, 0x355823688, 0x28e1c5d081, 0x655823888, 0xc55823688, 0x2a1985b081, 0x2a1985b081, 0x353823688, 0x2819a5b081, 0x2819a5b081,
   0xc53823688, 0x4419a5b081, 0x4419a5b081, 0xc53823688, 0xa53823688, 0xa53823688, 0x2d19a5b081, 0x353823688, 0x2b19c5b081, 0xc53823688, 0x5519c5b081, 0xc53823688,
   0xa53823688, 0x2d19a5b081, 0x2d19a5b081, 0x3ab823688, 0x5519c5b081, 0x5519c5b081, 0xc6b823688, 0xc6b823688, 0xc6b823688, 0xa53823688, 0x353823688, 0xa53823688,
   0xa53823688, 0xa53823688, 0xa53823688, 0x666aa3a88, 0xa5eaa3888, 0xc63aa3688, 0xa63aa3688, 0xc5d8a3888, 0xc5d8a3888, 0xc6b8a3688, 0xc6b8a3688, 0x655985b081,
   0xc6b8a3688, 0xc6b8a3688, 0xa738a3688, 0xa738a3688, 0x31eaa3a88, 0x39eaa3888, 0x2ba985b081, 0x666aa3a88, 0x666aa3a88, 0xa5eaa3888, 0x31eaa3a88, 0xa5eaa3888,
   0x39eaa3888, 0xc63aa3688, 0xc63aa3688, 0xa73aa3688, 0x333aa3688, 0x5511c11a049, 0x14c1d619409, 0x15223823409, 0x54438c3281, 0x234aab680249, 0x569456c2049, 0x11d28ad8409,
   0x15363823409, 0x54638c3281, 0x1953046c2049, 0x15063823409, 0x14c688d8409, 0x541cd03281, 0x5c5c712201, 0x285db03281, 0xc63ae2408, 0x757146d0049, 0x152e08d8409, 0xd7146d0049,
   0x11a608d8409, 0x15c608d8409, 0x541cd03281, 0x2c5cb03281, 0x2a5cd03281, 0x66c72a408, 0x758d38d0049, 0xa8c88d8409, 0x2a8c88d8409, 0x2a438c3281, 0xd8d38d0049, 0x758d38d0049,
   0xab08ad8409, 0x2ad08cd8409, 0x54238c3281, 0x32b08ad8409, 0x2a638c3281, 0x54638c3281, 0x66c72a408, 0xab08ad8409, 0x2ad08cd8409, 0x2a238c3281, 0x2ad08cd8409, 0x54238c3281,
   0x54238c3281, 0x642762408, 0x54638c3281, 0x3aa71a408, 0x54638c3281, 0x66a7a2408, 0x86a79a408, 0xc50718688, 0xc54718688, 0xc53928688, 0xc54718688, 0xc53928688,
   0xc55918688, 0xc54718688, 0xc54718688, 0xc55918688, 0xa53930688, 0xa53930688, 0x5473d0b081, 0x150618d8409, 0x14c688d8409, 0x220cb1b081, 0x2b0bd0b081, 0xc53960688,
   0x142e88d8409, 0xc7546d0049, 0x118688d8409, 0x14c688d8409, 0x220db1b081, 0x2d0db0b081, 0x2d0db0b081, 0xc53b60688, 0x2a8c88d8409, 0x1519b1b081, 0xa9488d8409, 0x329488d8409,
   0x1429b1b081, 0x329488d8409, 0x1429b1b081, 0x642931b081, 0xc456a0688, 0x654b32b081, 0x315760688, 0x654b32b081, 0xc55760688, 0xc55760688, 0xc53b60688, 0x316b60688,
   0xc55760688, 0xc53960688, 0xc53960688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_12 : checkChunk 4 12 6
  [0x231da5b081, 0x285da5b081, 0x850758688, 0x1612c2d8409, 0x11b18718409, 0x222585b081, 0x236685b081, 0x2865a5b081, 0xc54718688, 0x18234c3441, 0x2821a5b081, 0x222585b081,
   0xc44698688, 0x236685b081, 0xc6c698688, 0xc54718688, 0xc54718688, 0x16360758409, 0x2a5c85b081, 0x11a60758409, 0x222c85b081, 0x2a2c85b081, 0x222c85b081, 0x845898688,
   0x23ac85b081, 0x23ac85b081, 0x875898688, 0x355918688, 0x855958688, 0x855958688, 0x2c63a63081, 0xeb13ad0049, 0xab08718409, 0x2223a63081, 0x2c63a63081, 0x855958688,
   0xab08718409, 0x2223a63081, 0x2223a63081, 0x845898688, 0x355918688, 0x855958688, 0x15948718409, 0x2d19a5b081, 0x2d5985b081, 0x350918688, 0xab08718409, 0x16b08718409,
   0x2a2185b081, 0x14b08758409, 0x2821a5b081, 0x542185b081, 0x845898688, 0x16b08718409, 0x2d6185b081, 0x656185b081, 0x875898688, 0x2d6185b081, 0x355918688, 0x2961c5b081,
   0x855958688, 0xc55918688, 0x541985b081, 0x2a1985b081, 0x345898688, 0x2819a5b081, 0x845898688, 0x4419a5b081, 0x845898688, 0xc45898688, 0x2d19a5b081, 0x375898688,
   0x5519c5b081, 0x875898688, 0x3ae898688, 0x355918688, 0xc55918688, 0xc55918688, 0x875898688, 0x875898688, 0x875898688, 0x875898688, 0x875898688, 0x875898688,
   0xc6c698688, 0xa74698688, 0xc6c698688, 0xa74698688, 0xc6c698688, 0x15318718409, 0x22569c680249, 0x6cad38d0049, 0x11958718409, 0x15358718409, 0x646ba63081, 0xc7558d0049,
   0x11858718409, 0x15858718409, 0x220bae3081, 0x2b0b2e3081, 0x2b0b2e3081, 0x853144688, 0x758d38d0049, 0xab08718409, 0x2a988718409, 0x1529ae3081, 0x6cad38d0049, 0xa948718409,
   0x32948718409, 0x1529ae3081, 0x2ad08718409, 0x1421ae3081, 0x65612e3081, 0x214744688, 0x855144688, 0x853144688, 0xc54144688, 0x232ba63081, 0x2a63c63081, 0x85501c688,
   0x232ba63081, 0x2a6bc63081, 0x85501c688, 0x2363c63081, 0xc6c01c688, 0xc5401c688, 0xc5401c688, 0x2c63a63081, 0xcd538d0049, 0xa948718409, 0x222ba63081, 0x2c6ba63081,
   0x856a1c688, 0xab08718409, 0x2223a63081, 0x2223a63081, 0xc54a1c688, 0x394a1c688, 0xc54a1c688, 0x15948718409, 0x2d19a63081, 0x4559c63081, 0x390a1c688, 0xa948718409,
   0x15948718409, 0x2c29a63081, 0x15948718409, 0x2a29c63081, 0x4429a63081, 0x856a1c688, 0x15948718409, 0x2d29a63081, 0x6529a63081, 0x3a6a1c688, 0x45a9a63081, 0x396a1c688,
   0x2c75a63081, 0x856a1c688, 0x856a1c688, 0x4419a63081, 0x2c19a63081, 0x396a1c688, 0x2a19c63081, 0x856a1c688, 0x4419a63081, 0x856a1c688, 0x856a1c688, 0x2d19a63081,
   0x3a6a1c688, 0x5519c63081, 0xc65c1c688, 0x3a6a1c688, 0x396a1c688, 0x856a1c688, 0x856a1c688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_18 : checkChunk 4 18 6
  [0x152e08d8409, 0x222e0ad8409, 0x2a638cb081, 0xe9556d0049, 0x669556d0049, 0xab08ad8409, 0x29d28cd8409, 0x14238cb081, 0x14328ad8409, 0x15638cb081, 0x2a328cd8409, 0x2a638cb081,
   0x54638cb081, 0xc54103688, 0xe9556d0049, 0x11a608d8409, 0x141cb0b081, 0x2c5cb0b081, 0xc54103688, 0x11a608d8409, 0x21a60ad8409, 0x2a0b8cb081, 0x22a60ad8409, 0x540b8cb081,
   0x440bacb081, 0xc6c083688, 0x2d0bacb081, 0x550bccb081, 0xc6c083688, 0x454bccb081, 0x354103688, 0x454bccb081, 0xc54103688, 0xa54103688, 0x757146d0049, 0xaae08d8409,
   0x152e08d8409, 0x222e0ad8409, 0x2a6c8cb081, 0x11a608d8409, 0x2c5cb0b081, 0x21a60ad8409, 0x2a0c8cb081, 0x2d4c8cb081, 0x454cccb081, 0x215903688, 0xa8c88d8409, 0x158c88d8409,
   0x142c8cb081, 0x158c88d8409, 0x15748cb081, 0x446cacb081, 0x2a6c8cb081, 0x213903688, 0xab08ad8409, 0x14b08ad8409, 0x142c8cb081, 0x14b08ad8409, 0x15ac8cb081, 0x446cacb081,
   0x2a6c8cb081, 0x215903688, 0x14b08ad8409, 0x141cb0b081, 0x2c5cb0b081, 0x215903688, 0x440cacb081, 0x2a0c8cb081, 0x343883688, 0x2d4c8cb081, 0x22b883688, 0x213903688,
   0x213903688, 0xc6c083688, 0xc6c083688, 0xc6c083688, 0xc6c083688, 0xc63083688, 0xa63083688, 0x152bb0b081, 0x5473d0b081, 0xc53023688, 0xc55023688, 0x550bd0b081,
   0xc65023688, 0x646bb0b081, 0xc55023688, 0xc55023688, 0x142e88d8409, 0x2a2e88d8409, 0x285db0b081, 0xcd546d0049, 0x118688d8409, 0x141db0b081, 0x285db0b081, 0x396a23688,
   0x118688d8409, 0x298688d8409, 0x280db0b081, 0x2a8688d8409, 0x540dd0b081, 0x540dd0b081, 0x396a23688, 0x2d0db0b081, 0x550dd0b081, 0x3a6a23688, 0x5475d0b081, 0x316a23688,
   0x5475d0b081, 0x316a23688, 0xa56a23688, 0x158c88d8409, 0x155cd0b081, 0x545cd0b081, 0x2c5cb0b081, 0x350823688, 0xa9488d8409, 0x159488d8409, 0x141cb0b081, 0x141cb0b081,
   0xc55823688, 0x2c5cb0b081, 0x355823688, 0xc55823688, 0x640cb0b081, 0x540cd0b081, 0x2c0cb0b081, 0x353823688, 0x540cd0b081, 0x540cd0b081, 0xc53823688, 0xa53823688,
   0xa53823688, 0x155cd0b081, 0x3ab823688, 0x155cd0b081, 0xc6b823688, 0xc6b823688, 0x353823688, 0x353823688, 0xa53823688, 0xa53823688, 0x152bb0b081, 0xc63023688,
   0x5473d0b081, 0xc53023688, 0x5473d0b081, 0xc53023688, 0xa53023688, 0x152bb0b081, 0xc65023688, 0x646bb0b081, 0xc55023688, 0x646bb0b081, 0xc55023688, 0xc55023688,
   0xc55023688, 0xc55023688, 0xc63023688, 0xc63023688, 0x545cd0b081, 0xc53023688, 0xa53023688, 0xa53023688, 0xa53023688, 0x155cd0b081, 0x2a2e08d8409, 0x2c5cb0b081,
   0x545cd0b081, 0x350823688, 0x11a608d8409, 0x141cb0b081, 0x141cb0b081, 0xc55823688, 0x2c5cb0b081, 0xc55823688, 0x355823688, 0xc55823688, 0x640cb0b081, 0x540cd0b081,
   0x353823688, 0x540cd0b081, 0xc53823688, 0x540cd0b081, 0xc53823688, 0xa53823688, 0x3ab823688, 0xc6b823688, 0xc6b823688, 0x545cd0b081, 0x353823688, 0x545cd0b081,
   0xc53823688, 0xa53823688, 0x353823688, 0xa53823688, 0xa53823688, 0x151db0b081, 0x545dd0b081, 0x310a23688, 0xa9488d8409, 0xa9488d8409, 0x1435b0b081, 0x5435d0b081,
   0x396a23688, 0x1535b0b081, 0x3a6a23688, 0x5475d0b081, 0x316a23688, 0xa56a23688, 0xa9488d8409, 0x141db0b081, 0x396a23688, 0x316a23688, 0x640db0b081, 0x540dd0b081,
   0x313a23688, 0x540dd0b081, 0xc53a23688, 0xa53a23688, 0x3a3a23688, 0xc63a23688, 0x313a23688, 0xa53a23688, 0x152bb0b081, 0x3a0a23688, 0x5473d0b081, 0x286bb0b081,
   0x310a23688, 0x310a23688, 0x310a23688, 0x142bb0b081, 0x642bb0b081, 0x142bb0b081, 0x316a23688, 0x642bb0b081, 0x142bb0b081, 0x396a23688, 0xa56a23688, 0x316a23688,
   0x152bb0b081, 0x3a6a23688, 0x152bb0b081, 0x3a6a23688, 0x3a6a23688, 0x646bb0b081, 0x286bb0b081, 0x316a23688, 0xa56a23688, 0x316a23688, 0x316a23688, 0x316a23688,
   0xa56a23688, 0x396a23688, 0x142bb0b081, 0x142bb0b081, 0x316a23688, 0x142bb0b081, 0x396a23688, 0x316a23688, 0x286bb0b081, 0x316a23688, 0x316a23688, 0x316a23688,
   0x396a23688, 0xa53a23688, 0x313a23688, 0x313a23688, 0xa53a23688, 0xc53a23688, 0xa53a23688, 0xc53a23688, 0x3a3a23688, 0xc63a23688, 0xc63a23688, 0x313a23688,
   0x313a23688, 0xa53a23688, 0xc53a23688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_24 : checkChunk 4 24 6
  [0x21c22a2a609, 0x6bb14710049, 0x2986a802609, 0x233a2a02609, 0x38455054c1, 0x21a62a02609, 0x23a62a02609, 0x320c5044c1, 0x2986a802609, 0x2b86a802609, 0x330d5054c1, 0x3c8cb014c1,
   0x568cd014c1, 0x8531ab088, 0x758d38d0049, 0xb94a802609, 0x6cad38d0049, 0xb94a802609, 0x1c54d802609, 0x1681b044c1, 0x1cb0aa02609, 0x16215444c1, 0x1dd0aa02609, 0x1a215444c1,
   0x56215814c1, 0x66c6ac088, 0x1cb0aa02609, 0x17615444c1, 0x1eb0aa02609, 0x1d615444c1, 0x67615414c1, 0x66c6ac088, 0x3aa19414c1, 0x39475c088, 0x3aa19414c1, 0x6547ac088,
   0xa5479c088, 0x3a609484c1, 0x56889884c1, 0x8538e8a88, 0x3aa18704c1, 0xc546e8888, 0xa546f0888, 0x3b083604c1, 0x8506e8a88, 0x39603a84c1, 0xc546e8888, 0x3b083604c1,
   0xc6c6e8888, 0xc546e8888, 0x3d4c3284c1, 0x8758f0a88, 0x8558f0a88, 0x67613604c1, 0x8758f0a88, 0xc558e0888, 0x67293284c1, 0x86b8e8c88, 0xc6b8e0888, 0xa538e0888,
   0x2986a802609, 0x33284604c1, 0x33284604c1, 0x56604604c1, 0x850758688, 0x3a604604c1, 0x56604604c1, 0x33604604c1, 0xc44698688, 0x67604604c1, 0x33604604c1, 0xc5ca98888,
   0x33604604c1, 0xc6c698688, 0xc54718688, 0xc54718688, 0xb94a802609, 0x3c444684c1, 0x3c6c4684c1, 0x33ac4684c1, 0x845898688, 0x33ac4684c1, 0x33ac4684c1, 0x85d898a88,
   0x355918688, 0x855958688, 0x2b98a802609, 0x3b014604c1, 0x2b3a2802609, 0x3b014604c1, 0x4681a604c1, 0x350918688, 0x47a94604c1, 0x345898688, 0x47a94604c1, 0x845898688,
   0x47a94604c1, 0x845898688, 0xc45898688, 0x67294604c1, 0x35d898888, 0x67294604c1, 0x85d898a88, 0x67294604c1, 0x85d898a88, 0xc5d898888, 0x67294604c1, 0x375898688,
   0x67294604c1, 0x875898688, 0x2f5898888, 0x355918688, 0xc55918688, 0xc55918688, 0xc55918688, 0x6729a604c1, 0x2f5918a88, 0x2f5918a88, 0xc55918688, 0xc55918688,
   0x85d898a88, 0x85d898a88, 0x85d898a88, 0x85d898a88, 0x875898688, 0x67614604c1, 0xc6c698688, 0xc6c698688, 0xc6c698688, 0xa74698688, 0xc6c698688, 0xc6c698688,
   0xc6c698688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_30 : checkChunk 4 30 6
  [0x6bb14710049, 0xb94a102609, 0x233aa102609, 0x1e32a102609, 0x38685084c1, 0x21c6a102609, 0x19605484c1, 0x2986a102609, 0x19605484c1, 0x38605484c1, 0x654143888, 0x1986a102609,
   0x3b085084c1, 0x1d872102609, 0x39485084c1, 0x47485484c1, 0x66c083888, 0x1986a102609, 0x3b085084c1, 0x1d872102609, 0x3b085084c1, 0x57085084c1, 0xc5c083888, 0x3b085084c1,
   0x3b085084c1, 0x66c083888, 0x3888b084c1, 0x354103688, 0x3888b084c1, 0x654143888, 0xa54103688, 0xbb0a102609, 0x23d4a102609, 0x17445084c1, 0xb94a102609, 0x2b98a102609,
   0x17445084c1, 0x23b8a102609, 0x17445084c1, 0x3a445084c1, 0x56445084c1, 0x213903688, 0x23d4a102609, 0x17ac5084c1, 0x3394a102609, 0x17ac5084c1, 0x666c5084c1, 0x215903688,
   0x3d4c5084c1, 0x578c5084c1, 0x343883688, 0x3d4c5084c1, 0x674c5084c1, 0x22b883688, 0x674c5084c1, 0x22b883688, 0x213903688, 0x213903688, 0x654103a88, 0x3d489484c1,
   0x66c103c88, 0x3a889484c1, 0x654103a88, 0xa54103688, 0xc5c083888, 0x57085084c1, 0xc5c083888, 0x66c083888, 0xa5c083888, 0x57085084c1, 0xc63083688, 0xa63083688,
   0xc63083688, 0xa63083688, 0x1986ab02609, 0x1b285084c1, 0x57085084c1, 0xc5d023888, 0x1b285084c1, 0x665023a88, 0x56705084c1, 0x655023888, 0x3a685084c1, 0x655023888,
   0xa53023688, 0x1b285084c1, 0xc5d023888, 0x655023888, 0x655023888, 0x3b085084c1, 0xc63023688, 0x57085084c1, 0xc63023688, 0xa63023688, 0xc63023688, 0xc63023688,
   0x5688d084c1, 0xc53023688, 0xa53023688, 0xa53023688, 0xa53023688, 0xb98ab02609, 0x17055084c1, 0x17055084c1, 0x38455084c1, 0x310a23688, 0x17355084c1, 0x656a23888,
   0x17355084c1, 0x39ea23888, 0x316a23688, 0x3d0d5084c1, 0x313a23688, 0x570d5084c1, 0xc53a23688, 0xa53a23688, 0x3d0d5084c1, 0x3a3a23688, 0x570d5084c1, 0xc63a23688,
   0xa63a23688, 0x3a3a23688, 0xc63a23688, 0x313a23688, 0xa53a23688, 0x3d055084c1, 0x17055084c1, 0x398a23888, 0x17055084c1, 0x3a0a23688, 0x38455084c1, 0x38455084c1,
   0x310a23688, 0x310a23688, 0x310a23688, 0x17355084c1, 0x316a23688, 0x1d355084c1, 0x656a23888, 0x656a23888, 0x17355084c1, 0x39ea23888, 0x1d355084c1, 0x39ea23888,
   0x31ea23a88, 0x38755084c1, 0x316a23688, 0x656a23888, 0x316a23688, 0x656a23888, 0x313a23688, 0x313a23688, 0xa53a23688, 0xc53a23688, 0xa53a23688, 0xc53a23688,
   0x3a3a23688, 0x3a3a23688, 0xa63a23688, 0xc63a23688, 0xa63a23688, 0xc63a23688, 0x3a3a23688, 0xc63a23688, 0xc63a23688, 0x313a23688, 0x313a23688, 0xa53a23688,
   0xc53a23688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_36 : checkChunk 4 36 6
  [0x23a22a0a609, 0x39a95014c1, 0xbb8a822609, 0x3b015014c1, 0x3881b014c1, 0x8531ab688, 0xe9556d0049, 0x29c62822609, 0x38215414c1, 0x31a62822609, 0x39615414c1, 0x3aa19414c1,
   0xc5412b688, 0x1a62822609, 0x3a0c5014c1, 0x380d5014c1, 0xc6c0ab688, 0x3d0d5014c1, 0x3b0e5014c1, 0xc6c0ab688, 0x35412b688, 0xc5412b688, 0xbd4a822609, 0xbb8a822609,
   0x3c84b014c1, 0x3b0aa22609, 0x3a0c5014c1, 0x3a0c5014c1, 0x8458b3688, 0x3d4c5014c1, 0x3d4c5014c1, 0x8758b3688, 0x215963688, 0x855973688, 0x2b58e822609, 0x3b015014c1,
   0x33b0aa22609, 0x3b015014c1, 0x4681d414c1, 0x210963688, 0x3d4a822609, 0x3354d822609, 0x38215414c1, 0x56215814c1, 0x8458b3688, 0x31a62822609, 0x39615414c1, 0x67615414c1,
   0x8758b3688, 0x56a19814c1, 0x215963688, 0xc55963688, 0x66295014c1, 0x46295814c1, 0x3438a3688, 0x46295814c1, 0x8438ab688, 0xa438a3688, 0x67295014c1, 0x22b8a3688,
   0x67295014c1, 0x86b8ab688, 0xc6b8a3688, 0x213963688, 0xa539a3688, 0xc50718688, 0xc54718688, 0xc54718688, 0xc55918688, 0xc55918688, 0xa53930688, 0xc60698688,
   0xc6c698688, 0xc6c698688, 0xc63aa0688, 0x875898688, 0x86b8a8688, 0x875898688, 0x86b8a8688, 0xc6c698688, 0xc6c698688, 0xc6c698688, 0x33604644c1, 0xc50760688,
   0x3a604644c1, 0x33604644c1, 0xc456a0688, 0x33604644c1, 0xc656a0688, 0xc55760688, 0xbb0aa22609, 0x30454644c1, 0x3b0aa22609, 0x32254644c1, 0x32254644c1, 0x386aa0688,
   0x31a54644c1, 0x33a54644c1, 0x3a6aa0688, 0x316b60688, 0x316b60688, 0x33b0aa22609, 0x31414644c1, 0x5081c644c1, 0x390960688, 0x66294644c1, 0x66294644c1, 0x3438a0688,
   0x66294644c1, 0xc438a0688, 0xa438a0688, 0x614c54c4c1, 0x3ab8a0688, 0x674c54c4c1, 0xc6b8a0688, 0xc6b8a0688, 0x393960688, 0xa539a0688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_42 : checkChunk 4 42 6
  [0x3d604644c1, 0xc606a0688, 0xc50760688, 0xc50760688, 0x3a684644c1, 0x3a684644c1, 0xc456a0688, 0x3ba84644c1, 0xc656a0688, 0xc55760688, 0xc55760688, 0x3438a0688,
   0xc438a0688, 0xc438a0688, 0xc63aa0688, 0xc63aa0688, 0xc53960688, 0x31414644c1, 0x3081a644c1, 0x390960688, 0x66294644c1, 0x3438a0688, 0xc438a0688, 0xc438a0688,
   0x3ab8a0688, 0xc6b8a0688, 0xc6b8a0688, 0x393960688, 0xc53960688, 0x314446c4c1, 0x310b60688, 0x3d4a822609, 0x322c46c4c1, 0x386aa0688, 0x31ac46c4c1, 0x3a6aa0688,
   0x316b60688, 0x322c46c4c1, 0x303aa0688, 0xc43aa0688, 0x3a3aa0688, 0xc63aa0688, 0x31414644c1, 0x3606a0688, 0x3081a644c1, 0x310760688, 0x310760688, 0x66294644c1,
   0x3a294644c1, 0x3056a0688, 0x3a294644c1, 0xc456a0688, 0xc456a0688, 0x31a94644c1, 0x3656a0688, 0x3ba94644c1, 0xc656a0688, 0xc656a0688, 0x30a9a644c1, 0x315760688,
   0xc55760688, 0x315760688, 0xc55760688, 0xa466a0688, 0x3066a0688, 0xa466a0688, 0xa466a0688, 0x3666a0688, 0xa666a0688, 0xa666a0688, 0x316760688, 0xa567a0688,
   0x8b0a162609, 0x3a6850c4c1, 0xcad38d0049, 0x28c62162609, 0x1ba850c4c1, 0x30a62162609, 0x1ba850c4c1, 0x3a6850c4c1, 0x855144688, 0x18a62162609, 0x3d4850c4c1, 0x3b8850c4c1,
   0xc6c084688, 0x3d4850c4c1, 0x3d4850c4c1, 0xc6c084688, 0x394144688, 0xc54144688, 0x28d0a162609, 0x114450c4c1, 0x30b0a162609, 0x114450c4c1, 0x504450c4c1, 0x213b44688,
   0x2858e162609, 0x162c50c4c1, 0x30a62162609, 0x11ac50c4c1, 0x606c50c4c1, 0x216b44688, 0x560c50c4c1, 0x383a84688, 0x614c50c4c1, 0x223a84688, 0x213b44688, 0x855144688,
   0xc54144688, 0xc65084688, 0xc6c084688, 0xc63084688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_48 : checkChunk 4 48 6
  [0x1d7050c4c1, 0xc6302c688, 0x85302c688, 0x85302c688, 0x1ba850c4c1, 0x36602c688, 0x85602c688, 0x85602c688, 0xc6302c688, 0xc6302c688, 0x85302c688, 0x118550c4c1,
   0x350c2c688, 0xb588962609, 0x163550c4c1, 0x656a23888, 0x117454c4c1, 0x396a23888, 0x560d50c4c1, 0x353c2c688, 0x853c2c688, 0x363c2c688, 0x118550c4c1, 0x36062c688,
   0x304550c4c1, 0x35062c688, 0x35062c688, 0x163550c4c1, 0x163550c4c1, 0x35662c688, 0x1c3550c4c1, 0x85662c688, 0x39662c688, 0x317146c4c1, 0x36662c688, 0x307550c4c1,
   0x35662c688, 0x35662c688, 0xc5462c688, 0x35462c688, 0xc5462c688, 0xc5462c688, 0x3ac62c688, 0x35462c688, 0x8b0a122609, 0x177050c4c1, 0x16a8b0c4c1, 0x567050c4c1,
   0x393144688, 0x18c6a122609, 0x28c6a122609, 0x3d4850c4c1, 0x578850c4c1, 0xc6c084688, 0x30a72122609, 0x3d4850c4c1, 0x674850c4c1, 0xc6c084688, 0x3c88b0c4c1, 0xc54144688,
   0x5688d0c4c1, 0x394144688, 0xa54184688, 0x18c6a122609, 0x176054c4c1, 0x875084688, 0x176054c4c1, 0xc65084688, 0x395144688, 0x74850c4c1, 0x578850c4c1, 0x363084688,
   0x578850c4c1, 0x86b084688, 0xa63084688, 0x674850c4c1, 0x363084688, 0x674850c4c1, 0xc63084688, 0xa63084688, 0x393144688, 0x853144688, 0x393144688, 0xa53184688,
   0x8b0a122609, 0x118550c4c1, 0x8b0a122609, 0x118550c4c1, 0x1085b0c4c1, 0x504550c4c1, 0x213b44688, 0x162554c4c1, 0x11a554c4c1, 0x216b44688, 0x560d50c4c1, 0x383a84688,
   0x518d50c4c1, 0x223a84688, 0x213b44688, 0x213b44688, 0x504550c4c1, 0x118550c4c1, 0x344684688, 0x518550c4c1, 0x118550c4c1, 0x225684688, 0x1085b0c4c1, 0x214744688,
   0x214744688, 0x214744688, 0x560d50c4c1, 0x3c0d50c4c1, 0x344684688, 0x518d50c4c1, 0x318d50c4c1, 0x22c684688, 0x308db0c4c1, 0x214744688, 0x214744688, 0x214744688,
   0x162554c4c1, 0x345684688, 0x11a554c4c1, 0x225684688, 0x215744688, 0x344684688, 0x344684688, 0x22c684688, 0x22c684688, 0x214744688, 0xc54144688, 0xc54144688,
   0x853144688, 0xc53144688, 0xc6c084688, 0xa63084688, 0xa63084688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_54 : checkChunk 4 54 6
  [0x674854c4c1, 0xc6302c688, 0x85302c688, 0xc5302c688, 0x36602c688, 0x674854c4c1, 0xc6302c688, 0xc6302c688, 0x85302c688, 0xc5302c688, 0xbb08b22609, 0x114654c4c1,
   0x1086d4c4c1, 0x604654c4c1, 0x350c2c688, 0xb588b22609, 0x162654c4c1, 0x2d6a1c888, 0x116654c4c1, 0x2d6a1c888, 0x660e54c4c1, 0x660e54c4c1, 0x353c2c688, 0x660e54c4c1,
   0x853c2c688, 0xc53c2c688, 0x614e54c4c1, 0x363c2c688, 0x353c2c688, 0x353c2c688, 0x614654c4c1, 0x118554c4c1, 0x36062c688, 0x1085d4c4c1, 0x35062c688, 0x35062c688,
   0x35062c688, 0x162554c4c1, 0x162554c4c1, 0x35662c688, 0x39662c688, 0x11a554c4c1, 0x36662c688, 0x35662c688, 0xc5462c688, 0x35462c688, 0x35462c688, 0xc5462c688,
   0xc5462c688, 0x3ac62c688, 0x3ac62c688, 0x35462c688, 0x674854c4c1, 0xc6501c688, 0xa6601c688, 0x85501c688, 0xa5401c688, 0xa5401c688, 0x674854c4c1, 0xc6c01c688,
   0xc6c01c688, 0xc5401c688, 0xa5401c688, 0xa5401c688, 0xc6501c688, 0xc6c01c688, 0xc6c01c688, 0xa5401c688, 0x614654c4c1, 0x3a0a1c688, 0x390a1c688, 0x604554c4c1,
   0x390a1c688, 0x390a1c688, 0x162554c4c1, 0x396a1c688, 0x856a1c688, 0x3a6a1c688, 0x396a1c688, 0xa54a1c688, 0x394a1c688, 0xa54a1c688, 0xa54a1c688, 0x234a9c688,
   0x394a1c688, 0x614654c4c1, 0x3a0a1c688, 0x390a1c688, 0x390a1c688, 0x660e54c4c1, 0x660e54c4c1, 0x394a1c688, 0xa54a1c688, 0x614e54c4c1, 0x234a9c688, 0x394a1c688,
   0x394a1c688, 0x162654c4c1, 0x396a1c688, 0x3a6a1c688, 0xa54a1c688, 0x394a1c688, 0xa54a1c688, 0x234a9c688, 0x36061c688, 0x36061c688, 0x35061c688, 0x35061c688,
   0x35061c688, 0xa5461c688, 0x35461c688, 0x35461c688, 0xa5461c688, 0xc5461c688, 0x3ac61c688, 0x3ac61c688, 0x35461c688, 0x35461c688, 0x35461c688, 0x85561c688,
   0x35561c688, 0x85561c688, 0x36561c688, 0x35561c688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_60 : checkChunk 4 60 6
  [0x65998a1a049, 0x10bd6881a049, 0x11a608d8409, 0x13328720409, 0x1a3608e0409, 0x346bb0c081, 0xd5304702049, 0x150618d8409, 0x13c68720409, 0x14e95881a049, 0x13c68720409, 0x19a608e0409,
   0x220cb1b081, 0x270dccd081, 0x2b868730409, 0x270dccd081, 0x330dd1d081, 0x88b9a8650, 0x10eb18a1a049, 0x56b18a1a049, 0xa8c88d8409, 0x1a9488e8409, 0x1a9488e8409, 0x1519b1b081,
   0x1ab08ae0409, 0x1ab08ae0409, 0x142195b081, 0x2bd08720409, 0x1621ae4081, 0x1ab08ae0409, 0x1ab08ae0409, 0x142195b081, 0x3421a5c081, 0x3421a5c081, 0x684668850, 0x54e1c5c081,
   0x54e1c5c081, 0x54c718650, 0x58e139e081, 0x50c758650, 0x54e1c5c081, 0x54e1c5c081, 0x68c7a8850, 0x68c7a8850, 0xa8c718650, 0x52c658650, 0x354b364081, 0x6ac668850,
   0x6ac668850, 0x2759364081, 0x4eb860850, 0x8ab868650, 0xcab860650, 0x4f3860850, 0x8b3868650, 0xab3860650, 0x13328720409, 0x22358718409, 0x22eca5c081, 0x265da64081,
   0x2c318758409, 0x265da64081, 0x346ca5c081, 0x888758650, 0x1a12d2e0409, 0x2825641681, 0x2621a64081, 0x21a58718409, 0x2621a64081, 0x22a58718409, 0x222585b081, 0x3225a5c081,
   0xc84658650, 0x28e1c5d081, 0x2a858718409, 0x22e5a5c081, 0x52e5c5c081, 0xc8c718650, 0x4ccb58850, 0x5665c64081, 0x50c758650, 0x3465a5c081, 0xc8c718650, 0xa8c718650,
   0x2ad08718409, 0x2223a63081, 0x2823c6b081, 0x2ad08718409, 0x2223a63081, 0x3223a64081, 0x885858650, 0x4cd958850, 0x3463a64081, 0x88d958650, 0x88d958650, 0x4419a5b081,
   0x2a1985b081, 0x545858650, 0x2619a64081, 0x4c5858850, 0x4619c65081, 0x2619a64081, 0x545858650, 0x4419a5b081, 0x4419a5b081, 0x885858650, 0x885858650, 0xc85858650,
   0x2719c65081, 0x4cd958850, 0x5519c5b081, 0x5519c5b081, 0x88d958650, 0x88d958650, 0xc8d918650, 0x4cd958850, 0x94d998650, 0x54d918650, 0x88d958650, 0xc8d918650,
   0x10bba881a049, 0x11a608d8409, 0x14c688d8409, 0x19a608e0409, 0x141cb0b081, 0x265cb0c081, 0x445cd4b081, 0x68c143850, 0x19a608e0409, 0x21a60ad8409, 0x2a0b8cb081, 0x2cc688d8409,
   0x260cacc081, 0x1aa608e0409, 0x22a60ad8409, 0x340bb0c081, 0x340bb0c081, 0x340bb0c081, 0x6ac043850, 0x28cdccd081, 0x1a8688e8409, 0x54ccccc081, 0x44ccccd081, 0x68c143850,
   0x5665ccc081, 0x50c143650, 0x44ccccd081, 0x44ccccd081, 0x68c143850, 0x68c143850, 0xa8c103650, 0x1ad488e0409, 0xa8c88d8409, 0x158c88d8409, 0x142c8cb081, 0x1a9488e8409,
   0x158c88d8409, 0x14ecacc081, 0x346cb0c081, 0x346cb0c081, 0x2a6c8cb081, 0x40b903650, 0x1ab08ae0409, 0x14b08ad8409, 0x141cb0b081, 0x445cd4b081, 0x2c5cb0b081, 0x40d903650,
   0x340cb0c081, 0x340cb0c081, 0x2a0c8cb081, 0x543843650, 0x44ccccd081, 0x2cccacc081, 0x40b903650, 0x80b943650, 0x80b943650, 0x40b903650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_66 : checkChunk 4 66 6
  [0x18f5d0d081, 0x1a3608e0409, 0x14ecb0c081, 0x54ccd0c081, 0x68d023850, 0x2c2e88d8409, 0x265cb0c081, 0x346bb0c081, 0x346bb0c081, 0x68d023850, 0x565cd0c081, 0x50b023650,
   0x346bb0c081, 0x346bb0c081, 0x68d023850, 0x68d023850, 0xa8b023650, 0x265cb0c081, 0x545cd0b081, 0x68d023850, 0x50d023650, 0x545cd0b081, 0x68d023850, 0x68d023850,
   0x50b023650, 0x54ccd0c081, 0xc8b023650, 0x54ccd0c081, 0xc8b023650, 0xa8b023650, 0x565cd0c081, 0x50b023650, 0x354bd0c081, 0x354bd0c081, 0xc8b023650, 0xa8b023650,
   0xa8b023650, 0xb0b023650, 0xa8b023650, 0xa8b023650, 0xa8b023650, 0xa8b023650, 0x1ad488e0409, 0x141db0b081, 0x161db0c081, 0x541dd0b081, 0x68ea23850, 0x50ea23650,
   0x68ea23850, 0x340db0c081, 0x340db0c081, 0x50ba23650, 0x560dd0c081, 0x50ba23650, 0x340db0c081, 0x340db0c081, 0xc8ba23650, 0xa8ba23650, 0xa8ba23650, 0x50ba23650,
   0x54cdd0c081, 0xc8ba23650, 0xa8ba23650, 0xb0ba23650, 0xa8ba23650, 0xa8ba23650, 0x342bb0c081, 0x142bb0b081, 0x50ea23650, 0x182bb0b081, 0x50ea23650, 0x342bb0c081,
   0x142bb0b081, 0x68ea23850, 0x68ea23850, 0x68ea23850, 0x286bb0b081, 0x50ea23650, 0x68ea23850, 0x68ea23850, 0x50ea23650, 0x68ea23850, 0x68ea23850, 0xa8ba23650,
   0xa8ba23650, 0x50ba23650, 0xb0ba23650, 0x50ba23650, 0xa8ba23650, 0xa8ba23650, 0xc8ba23650, 0xa8ba23650, 0xa8ba23650, 0xc8ba23650, 0x50ba23650, 0xa8ba23650,
   0xc8ba23650, 0xa8ba23650, 0xc8ba23650, 0xb0ba23650, 0x50ba23650, 0xa8ba23650, 0xa8ba23650, 0xc8ba23650, 0x1153056c2049, 0xa0e58d8409, 0xcac88d8409, 0x21a60ad8409,
   0x221c85b081, 0x2863acb081, 0x446bacb081, 0x888758650, 0x1153056c2049, 0x150618d8409, 0x14c688d8409, 0x21a60ad8409, 0x220cb1b081, 0x2b0bccb081, 0x530dd1b081, 0xc8c718650,
   0x22061ad8409, 0x2a0c701681, 0x280bacb081, 0x22a60ad8409, 0x540b8cb081, 0x420cd5b081, 0xc84658650, 0x50c758650, 0x454bccb081, 0xc8c718650, 0xa8c718650, 0x14895891a049,
   0xa8c88d8409, 0x2a8c88d8409, 0x1519b1b081, 0xab08ad8409, 0x2ad08cd8409, 0x142195b081, 0x1821d5b081, 0x2ad08cd8409, 0x142195b081, 0x542185b081, 0x885858650, 0x656185b081,
   0x54d918650, 0x54d918650, 0x656185b081, 0x88d958650, 0x88d958650, 0x22ac8ad8409, 0x158c88d8409, 0x1419b1b081, 0x4559c5b081, 0x2d5985b081, 0x548918650, 0xab08ad8409,
   0x2ad08cd8409, 0x14b08ad8409, 0x142195b081, 0x14b08ad8409, 0x1821d5b081, 0x542185b081, 0x542185b081, 0x885858650, 0x656185b081, 0x2d6185b081, 0x54d918650, 0x2961c5b081,
   0x54d918650, 0x88d958650, 0xc8d918650, 0x541985b081, 0x4419a5b081, 0x2a1985b081, 0x543860650, 0x2819a5b081, 0x543860650, 0x4419a5b081, 0x4419a5b081, 0x883868650,
   0x883868650, 0xa83860650, 0x88b9a8650, 0x58b960650, 0x54b9a0650, 0x88b9a8650, 0xa8b9a0650, 0x575858650, 0x8b5858650, 0x8b3868650, 0x575858650, 0x8b5858650,
   0x8b3868650, 0x534658650, 0x534658650, 0x285da5b081, 0x445ca5b081, 0xc88760650, 0x2a12c2d8409, 0x2a0c701681, 0x2821a5b081, 0x2ac608d8409, 0x222585b081, 0x522585b081,
   0xc85660650, 0x50d760650, 0x546585b081, 0xc8d760650, 0xc8d760650, 0x329488d8409, 0x222c85b081, 0x2a2c85b081, 0x329488d8409, 0x222c85b081, 0x422ca5b081, 0x586a60650,
   0x50eb60650, 0x446ca5b081, 0x50eb60650, 0xa8eba0650, 0x4419a5b081, 0x2a1985b081, 0x543860650, 0x2819a5b081, 0x543860650, 0x4419a5b081, 0x4419a5b081, 0xc83860650,
   0xa83860650, 0xa83860650, 0x54b9a0650, 0xa8b9a0650, 0xa8b9a0650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_72 : checkChunk 4 72 6
  [0x2b19c5b081, 0x531dc5b081, 0xc88760650, 0x508760650, 0x445ca5b081, 0xc88760650, 0xa887a0650, 0x2a12c2d8409, 0x2825641681, 0x2821a5b081, 0x29c608d8409, 0x542185b081,
   0x522585b081, 0xc85660650, 0x2961c5b081, 0x636685b081, 0xc8d760650, 0x50d760650, 0x546585b081, 0xc8d760650, 0xc8d760650, 0x442c641681, 0x54b823650, 0x503a60650,
   0x4419a5b081, 0xc83860650, 0x421ca5b081, 0xc83860650, 0xa83860650, 0x50bb60650, 0x531dc5b081, 0xc8b960650, 0xa8b9a0650, 0xa8b9a0650, 0xa8b9a0650, 0x4419a5b081,
   0x543860650, 0x543860650, 0x4419a5b081, 0xc83860650, 0x4419a5b081, 0xc83860650, 0xa83860650, 0x54b9a0650, 0x5519c5b081, 0xc8b960650, 0xa8b9a0650, 0xa8b9a0650,
   0xa8b9a0650, 0x329488d8409, 0x222c85b081, 0x2a2c85b081, 0x422ca5b081, 0x586a60650, 0x50eb60650, 0xa8eba0650, 0x421ca5b081, 0x503a60650, 0x503a60650, 0x421ca5b081,
   0xc83a60650, 0xa83a60650, 0xa8bba0650, 0x542185b081, 0x2a2185b081, 0x505660650, 0x2821a5b081, 0x505660650, 0x542185b081, 0x542185b081, 0xc85660650, 0xc85660650,
   0xc85660650, 0x2961c5b081, 0x50d760650, 0xc8d760650, 0xc8d760650, 0x50d760650, 0xc8d760650, 0xc8d760650, 0xa86660650, 0x506660650, 0x506660650, 0xa86660650,
   0xa86660650, 0xa86660650, 0xa86660650, 0x50e760650, 0xa8e7a0650, 0xa8e7a0650, 0x148d18b1a049, 0x11858718409, 0x15858718409, 0x21a58718409, 0x14238cb081, 0x2863acb081,
   0x54638cb081, 0x88d144650, 0x21a58718409, 0x2a0b8cb081, 0x280bacb081, 0x22a58718409, 0x540b8cb081, 0x440bacb081, 0xcac044650, 0x54c184650, 0x454bccb081, 0xc8c144650,
   0xa8c184650, 0x22d48718409, 0x16b08718409, 0x142c8cb081, 0x446cacb081, 0x2a6c8cb081, 0x40bb44650, 0x22d48718409, 0x15948718409, 0x142c8cb081, 0x446cacb081, 0x2a6c8cb081,
   0x40eb44650, 0x440cacb081, 0x2a0c8cb081, 0x583a44650, 0x80bb44650, 0x40bb44650, 0x286bb0b081, 0x5473d0b081, 0x88b02c650, 0x54b02c650, 0x5473d0b081, 0x88b02c650,
   0x88b02c650, 0x286bb0b081, 0x646bb0b081, 0x88e02c650, 0x54e02c650, 0x646bb0b081, 0x88e02c650, 0x88e02c650, 0x54b02c650, 0x545cd0b081, 0x88b02c650, 0x88b02c650,
   0x88b02c650, 0x88b02c650, 0x22b88b18409, 0x1435b0b081, 0x1835b0b081, 0x5435d0b081, 0x68ea23850, 0x540dd0b081, 0x54bc2c650, 0x54bc2c650, 0x540dd0b081, 0x88bc2c650,
   0x88bc2c650, 0x642bb0b081, 0x142bb0b081, 0x54e62c650, 0x182bb0b081, 0x54e62c650, 0x642bb0b081, 0x142bb0b081, 0x88e62c650, 0x88e62c650, 0x58e62c650, 0xc8c62c650,
   0x54c62c650, 0x54c62c650, 0xc8c62c650, 0xc8c62c650, 0xc8c62c650, 0xc8c62c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_78 : checkChunk 4 78 6
  [0x21a58718409, 0x11858718409, 0x2a0b8cb081, 0x15858718409, 0x280bacb081, 0x440bacb081, 0x440bacb081, 0xcac044650, 0x2b0bccb081, 0x550bccb081, 0xc8c144650, 0x294bccb081,
   0x54c184650, 0xa8c184650, 0xa8c184650, 0x21a58718409, 0x14238cb081, 0x1823acb081, 0x54238cb081, 0x8b5044650, 0x54d184650, 0x88d144650, 0x440bacb081, 0x2a0b8cb081,
   0x563044650, 0x280bacb081, 0x563044650, 0x440bacb081, 0x440bacb081, 0x8ab044650, 0x8ab044650, 0xaa3044650, 0x54b184650, 0x550bccb081, 0x88b144650, 0x88b144650,
   0x54b184650, 0x88b144650, 0xa8b184650, 0x22d48718409, 0xab08718409, 0x142c8cb081, 0x22b88718409, 0x15748cb081, 0x446cacb081, 0x2a6c8cb081, 0x40bb44650, 0x22d48718409,
   0x142c8cb081, 0x446cacb081, 0x40eb44650, 0x440cacb081, 0x2a0c8cb081, 0x583a44650, 0x454cccb081, 0x40bb44650, 0x80bb44650, 0x40bb44650, 0x440bacb081, 0x2a0b8cb081,
   0x14238cb081, 0x544644650, 0x550bccb081, 0x152bacb081, 0x40c744650, 0x80d744650, 0x40c744650, 0x40c744650, 0x440bacb081, 0x2a0b8cb081, 0x2a0b8cb081, 0x544644650,
   0x550bccb081, 0x2d0bacb081, 0x40c744650, 0xa0c784650, 0x40c744650, 0x40c744650, 0x54238cb081, 0x14238cb081, 0x545644650, 0x80d744650, 0x40d744650, 0xa84644650,
   0x544644650, 0x544644650, 0xa0c784650, 0x40c744650, 0x1b2bd0b081, 0x550bd0b081, 0x88b02c650, 0x286bb0b081, 0x54b02c650, 0x88b02c650, 0xc8b02c650, 0x54e02c650,
   0x88e02c650, 0x54b02c650, 0x550bd0b081, 0x88b02c650, 0x88b02c650, 0x54b02c650, 0x88b02c650, 0xc8b02c650, 0x22b88b18409, 0x1435b0b081, 0x1835b0b081, 0x5435d0b081,
   0x4cea1c850, 0x540dd0b081, 0x280db0b081, 0x54bc2c650, 0x280db0b081, 0x54bc2c650, 0x540dd0b081, 0x540dd0b081, 0x88bc2c650, 0x88bc2c650, 0xc8bc2c650, 0x642bb0b081,
   0x142bb0b081, 0x54e62c650, 0x182bb0b081, 0x54e62c650, 0x88e62c650, 0x58e62c650, 0xc8c62c650, 0x54c62c650, 0x54c62c650, 0x54c62c650, 0x54c62c650, 0xc8c62c650,
   0xc8c62c650, 0xc8c62c650, 0x54c01c650, 0x550bccb081, 0x88d01c650, 0x88d01c650, 0x2863acb081, 0x54c01c650, 0x88d01c650, 0xa8c01c650, 0x54c01c650, 0x88d01c650,
   0xa8c01c650, 0x54c01c650, 0x550bccb081, 0xc8c01c650, 0xa8c01c650, 0x294bccb081, 0x54c01c650, 0xa8c01c650, 0xa8c01c650, 0x54c01c650, 0xa8c01c650, 0xa8c01c650,
   0x54d01c650, 0x88d01c650, 0x88d01c650, 0xa8c01c650, 0xa8c01c650, 0x54c01c650, 0xa8c01c650, 0xa8c01c650, 0x442cacb081, 0x58ea1c650, 0x58ea1c650, 0x442cacb081,
   0x88ea1c650, 0x88ea1c650, 0xa8ca1c650, 0x58ca1c650, 0x58ca1c650, 0xa8ca1c650, 0xa8ca1c650, 0xa8ca1c650, 0xa8ca1c650, 0x440dacb081, 0x2c0d8cb081, 0x58ca1c650,
   0x280dacb081, 0x58ca1c650, 0xa8ca1c650, 0xa8ca1c650, 0x54258cb081, 0x58ea1c650, 0x58ea1c650, 0x88ea1c650, 0xa8ca1c650, 0x58ca1c650, 0x58ca1c650, 0xa8ca1c650,
   0xa8ca1c650, 0xa8c61c650, 0x54c61c650, 0x54c61c650, 0x54c61c650, 0x54c61c650, 0xa8c61c650, 0xa8c61c650, 0xc8c61c650, 0x88d61c650, 0x54d61c650, 0x54d61c650,
   0x88d61c650, 0x88d61c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_84 : checkChunk 4 84 6
  [0xcd4b803409, 0x21a63a03409, 0x2360660681, 0x14cd5881a049, 0x15363803409, 0x143ab803409, 0x223a3a03409, 0x5470708681, 0x223a3a03409, 0x2868708681, 0x2868708681, 0x4470748681,
   0x688760850, 0x21a63a03409, 0x2b08708681, 0x2948708681, 0x22a63a03409, 0x5508708681, 0x4348760681, 0x684668850, 0x2986b803409, 0x2b08708681, 0x2b08708681, 0x2a86b803409,
   0x5508708681, 0x53087a0681, 0xc9ca58850, 0x44c8d48681, 0x54c718650, 0x4ccb58850, 0x44c8d48681, 0x68c7a8850, 0x68c7a8850, 0x22b8ba03409, 0x1594b803409, 0x1501760681,
   0x2a98b803409, 0x1594b803409, 0x1501760681, 0x44c1a60681, 0x2cc1a60681, 0x548918650, 0x45a9660681, 0x2b29660681, 0x543860650, 0x29a9668681, 0x4c3860850, 0x45a9660681,
   0x45a9660681, 0x883868650, 0x883868650, 0xa83860650, 0x6529660681, 0x2b29660681, 0x5ab860650, 0x2b29660681, 0x4eb860850, 0x6529660681, 0x6529660681, 0x8ab868650,
   0x8ab868650, 0xcab860650, 0x88b9a8650, 0x58b960650, 0x4cb960850, 0x88b9a8650, 0xa8b9a0650, 0x2b08360681, 0x55083a0681, 0x8886e8a50, 0x50c6e8a50, 0x44c8360681,
   0xc8c6e8850, 0xa8c6f0850, 0x2b08360681, 0x55083a0681, 0x898858a50, 0x518a58a50, 0x898858a50, 0x29603a8681, 0x6560360681, 0xc9ca58850, 0x51ca58a50, 0xa9ca58850,
   0x4e3a60a50, 0x55083a0681, 0xca3a60650, 0xaa3a60650, 0xaa3a60650, 0x2860668681, 0x2a3a3803409, 0x5460660681, 0x4468660681, 0xc98860850, 0x2b28660681, 0x5330660681,
   0x688760850, 0x4c8960850, 0x4468660681, 0x688760850, 0x688760850, 0x4468660681, 0x543860650, 0x4c3860850, 0x4468660681, 0xc83860650, 0x43a8660681, 0xc83860650,
   0xa83860650, 0x4e3a60a50, 0x4468660681, 0xca3a60650, 0x4468660681, 0xca3a60650, 0xaa3a60650, 0x4cb960850, 0x6328660681, 0xc8b960650, 0xa8b9a0650, 0xa8b9a0650,
   0xa8b9a0650, 0x2a98b803409, 0x2c44668681, 0x4444668681, 0x508b60650, 0x446c668681, 0x503a60650, 0x4c3a60850, 0x43ac668681, 0xc83a60650, 0xa83a60650, 0x446c668681,
   0x5a3a60650, 0xa8bba0650, 0x5501660681, 0x2b01660681, 0x560660650, 0x5501660681, 0x2b01660681, 0x508760650, 0x688760850, 0x508760650, 0x686660850, 0x506660650,
   0x506660650, 0x686660850, 0xa86660650, 0x686660850, 0xa86660650, 0x6a6660a50, 0x566660650, 0x68e760850, 0x50e760650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_90 : checkChunk 4 90 6
  [0x223ab103409, 0x1632b103409, 0x2868708681, 0x223ab103409, 0x1528708681, 0x4470748681, 0x2868708681, 0x58b144650, 0x21c6b103409, 0x1560748681, 0x1960748681, 0x5460788681,
   0x6b5044850, 0x2986b103409, 0x2860748681, 0x2860748681, 0x5460788681, 0x89d044a50, 0x5460788681, 0x58d144650, 0x4cd144850, 0x68d144850, 0x4548748681, 0x2b08708681,
   0x563044650, 0x2948708681, 0x4eb044850, 0x4548748681, 0x4548748681, 0x8ab044650, 0x8ab044650, 0xaa3044650, 0x5508708681, 0x2b08708681, 0x563044650, 0x2b08708681,
   0x4e3044a50, 0x5508708681, 0x5508708681, 0xca3044650, 0xaa3044650, 0xaa3044650, 0x5508708681, 0x58b144650, 0x4cb144850, 0x5508708681, 0x88b144650, 0x88b144650,
   0x88b144650, 0x58b144650, 0x4cb144850, 0x88b144650, 0xa8b184650, 0x4445748681, 0x2845708681, 0x1505708681, 0x544644650, 0x4445748681, 0x2845708681, 0x2845708681,
   0x425644650, 0x5505708681, 0x1505708681, 0x40c744650, 0x60c744850, 0x40c744650, 0x40c744650, 0x5465788681, 0x15a5748681, 0x545644650, 0x5465788681, 0x2865748681,
   0x425644650, 0x60d744850, 0x40d744650, 0x684644850, 0x544644650, 0x544644650, 0x62c644850, 0x42c644650, 0x42c644650, 0x60c744850, 0x40c744650, 0x2860748681,
   0x55c01c850, 0x4470748681, 0x4470748681, 0x89d01ca50, 0x89d01ca50, 0xa9c01c850, 0x4cc01c850, 0x6508748681, 0x88d01c650, 0x88d01c650, 0x2860748681, 0x4cc01c850,
   0x88d01c650, 0xa8c01c650, 0x4cc01c850, 0x88d01c650, 0xa8c01c650, 0x4446748681, 0x2846748681, 0x598a1c850, 0x6506748681, 0x588a1c650, 0x888a1c650, 0x588a1c650,
   0x6466748681, 0x58ea1c650, 0xa8ca1c650, 0x58ca1c650, 0xaa061c650, 0x56061c650, 0x56061c650, 0x88861c650, 0x54861c650, 0x88861c650, 0x54861c650, 0x54861c650,
   0x88d61c650, 0x54d61c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_96 : checkChunk 4 96 6
  [0x29c63823409, 0x15a870c681, 0x1ba870c681, 0x53a0664681, 0x6a8660850, 0x2a3a3823409, 0x2a6870c681, 0x2a6870c681, 0x547070c681, 0xc98858850, 0x547070c681, 0x588758850,
   0x4c8958850, 0x688760850, 0x1a63823409, 0x29c63823409, 0x2d4870c681, 0x2b8870c681, 0x53887a4681, 0x685660850, 0x31a63823409, 0x2d4870c681, 0x2d4870c681, 0x6348764681,
   0xc9d858850, 0x54c8d0c681, 0x58d758850, 0x4cd958850, 0x68d760850, 0x54870c681, 0x558870c681, 0x4c3860850, 0x4c3860850, 0x558870c681, 0xc83860850, 0xa83860850,
   0x654870c681, 0x4eb860850, 0x4eb860850, 0x654870c681, 0xcab860850, 0xcab860850, 0xa8b8e0850, 0xa8b8e0850, 0x2a78e823409, 0x1141764681, 0x32b0ba23409, 0x1141764681,
   0x50c1c64681, 0x4c8b58850, 0x6429664681, 0x6429664681, 0x4c3a60850, 0x4c3a60850, 0x6429664681, 0xc83a60850, 0xa83a60850, 0x518d70c681, 0x4f3a60850, 0xa8bae0850,
   0x5181664681, 0x2141664681, 0x5a8658850, 0x6141664681, 0x2141664681, 0x5a8658850, 0x688760850, 0x588758850, 0x6429664681, 0x6429664681, 0x2a29664681, 0x545658850,
   0x2a29664681, 0x545658850, 0x685660850, 0xc85658850, 0x518d70c681, 0x21a9664681, 0x575658850, 0x68d760850, 0x58d758850, 0xa84658850, 0x684668850, 0x544658850,
   0x544658850, 0x684668850, 0xa84658850, 0x6ac668850, 0x5ac658850, 0x5486e0850, 0xa886e0850, 0x558858850, 0xa98858850, 0x2a60664681, 0x5460664681, 0xc98868850,
   0x4c89a8850, 0x6887a8850, 0x6468664681, 0x4c3868850, 0x4c3868850, 0x622e664681, 0xc83868850, 0xc83868850, 0x32b0ba23409, 0x2045664681, 0x5045664681, 0x548ce8850,
   0x2235664681, 0x5235664681, 0x4c3c68850, 0x6141664681, 0x2141664681, 0x5a8668850, 0x6887a8850, 0x5486e8850, 0x684668850, 0x684668850, 0x544668850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_102 : checkChunk 4 102 6
  [0x558858850, 0x5460664681, 0xc98858850, 0xa98858850, 0x4c8958850, 0xa88798850, 0xa88798850, 0x6468664681, 0x545658850, 0x4c5858850, 0x6468664681, 0xc85658850,
   0xc85658850, 0xa84658850, 0xa84658850, 0xa84658850, 0x6141664681, 0x598a58850, 0x50c1c64681, 0x4c8b58850, 0xa88b98850, 0xa84a58850, 0xa84a58850, 0x5045664681,
   0x598a58850, 0xa88b98850, 0x2235664681, 0x5235664681, 0x4c6a58850, 0xa84a58850, 0xa84a58850, 0xca8658850, 0x5a8658850, 0xa88798850, 0x588758850, 0xc85658850,
   0xc85658850, 0x545658850, 0x283a3163409, 0x2a6870c681, 0x547070c681, 0x58b0c5850, 0x10a63163409, 0x28c63163409, 0x15a870c681, 0x1ba870c681, 0x646870c681, 0x6ae045850,
   0x30a63163409, 0x2a6870c681, 0x646870c681, 0x58e0c5850, 0x54870c681, 0x558870c681, 0x4eb045850, 0x4eb045850, 0x558870c681, 0xcab045850, 0xab3045850, 0x654870c681,
   0x4eb045850, 0xa8b0c5850, 0x504570c681, 0x118570c681, 0x584645850, 0x504570c681, 0x204570c681, 0x42c645850, 0x60c785850, 0x40c6c5850, 0x543570c681, 0x143570c681,
   0x586645850, 0x684645850, 0x584645850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_108 : checkChunk 4 108 6
  [0x142674d681, 0xa8cc1d850, 0xa8e61d850, 0x547070c681, 0x2a6870c681, 0x55c043850, 0x54c8d0c681, 0x58b143850, 0x68c143850, 0x58b143850, 0x54870c681, 0x558870c681,
   0x2d4870c681, 0x55d043850, 0x2b8870c681, 0x55d043850, 0x6b5043850, 0xc9d043850, 0x654870c681, 0x2d4870c681, 0x55d043850, 0x54c8d0c681, 0x58d143850, 0x68d143850,
   0x58d143850, 0x46870c681, 0x646870c681, 0x55d043850, 0x55d043850, 0x6b5043850, 0x646870c681, 0x55d043850, 0x68d143850, 0xcab043850, 0xab3043850, 0x5ab043850,
   0x573043850, 0xab3043850, 0xab3043850, 0xcab043850, 0x5ab043850, 0xa8b183850, 0x504570c681, 0x204570c681, 0x583a43850, 0x504570c681, 0x204570c681, 0x41ca43850,
   0x50c5d0c681, 0x40bb43850, 0x60cb43850, 0x40bb43850, 0x543570c681, 0x586a43850, 0xa83a43850, 0x583a43850, 0x685843850, 0x543843850, 0x543843850, 0xa1e843850,
   0x41d843850, 0x41d843850, 0x60d943850, 0x40b943850, 0x685843850, 0x545843850, 0x545843850, 0x685843850, 0x545843850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_4_114 : checkChunk 4 114 5
  [0x142e70d681, 0xc8bc2b850, 0x68e82b850, 0x68ea23850, 0x68dc23850, 0x68dc23850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_4  : ∀ bs ∈ enumerate 4 (outerLines 4) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 4 6 (outerLines 4) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 4).length = 119 := by decide +kernel
  exact (range_join (left := 60) (right := 59)
      (range_join (left := 30) (right := 30)
      (range_join (left := 12) (right := 18)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_0)
      (range_checked checked_4_6))
      (range_join (left := 6) (right := 12)
      (range_checked checked_4_12)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_18)
      (range_checked checked_4_24))))
      (range_join (left := 12) (right := 18)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_30)
      (range_checked checked_4_36))
      (range_join (left := 6) (right := 12)
      (range_checked checked_4_42)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_48)
      (range_checked checked_4_54)))))
      (range_join (left := 30) (right := 29)
      (range_join (left := 12) (right := 18)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_60)
      (range_checked checked_4_66))
      (range_join (left := 6) (right := 12)
      (range_checked checked_4_72)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_78)
      (range_checked checked_4_84))))
      (range_join (left := 12) (right := 17)
      (range_join (left := 6) (right := 6)
      (range_checked checked_4_90)
      (range_checked checked_4_96))
      (range_join (left := 6) (right := 11)
      (range_checked checked_4_102)
      (range_join (left := 6) (right := 5)
      (range_checked checked_4_108)
      (range_checked checked_4_114))))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 4).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_0 : checkChunk 5 0 10
  [0x5d7658c2049, 0x216e5ae0409, 0x657a4ac2049, 0x21aecb18409, 0x298f5d18409, 0x2c2f4958409, 0x585992b081, 0x9ae72c680249, 0x75ce58c2049, 0x14c8ee8c2049, 0x2cc5c958409, 0x21a5cb18409,
   0x28da91a201, 0x2991dd18409, 0x330bb63081, 0x2c31dd58409, 0x52cbaec081, 0x3531db18409, 0x384b92b081, 0x4a4b963081, 0x8d3514608, 0x11d7154c8049, 0x11d7154c8049, 0x21ba3ae0409,
   0xcb2bae0409, 0x1667544c8049, 0x29d2bce0409, 0x29d2bce0409, 0x334c75c081, 0x1b2179d081, 0x26363ce0409, 0x1b2179d081, 0x57216e5081, 0x6a4694608, 0x1d363ce0409, 0x386175c081,
   0x56616ec081, 0x56616ec081, 0x6ac694608, 0x386175c081, 0x51c69a808, 0x6a6175c081, 0x3a6175c081, 0xc9c695808, 0xa9c695808, 0xa9c695808, 0x2992b728409, 0x530d6e5081,
   0x2c333760409, 0x52cbaec081, 0x584e6ec081, 0x564c6ec081, 0x8d3514608, 0x21b63760409, 0x634c6ec081, 0x52ccaec081, 0x564c6ec081, 0x754754608, 0x2991e728409, 0x1b216e5081,
   0x57216e5081, 0xc9c695808, 0x18e1aec081, 0x1ae1af4081, 0x6a4694608, 0x2c31d760409, 0x58616ec081, 0x56616ec081, 0x754754608, 0x58616ec081, 0x714755608, 0x6a616f4081,
   0x754754608, 0xb14755608, 0x1ae98e5081, 0x18e98f5081, 0x6ad8d3808, 0x2535c728409, 0x6a698e5081, 0x46698e5081, 0x8d58d5808, 0x4a698e5081, 0x7558d3808, 0x68698f5081,
   0x7958d3808, 0xcd58d5808, 0x176c2ec081, 0x21b63760409, 0x636c2ec081, 0x436c2ec081, 0x6ad8d3808, 0x172c2f5081, 0x632c2f5081, 0x8d58d5808, 0x7558d3808, 0x42ec2ec081,
   0x7958d3808, 0x8d58d5808, 0x172c2f5081, 0x7654d3a08, 0x632c2f5081, 0x632c2f5081, 0xce54d4a08, 0xce54d4a08, 0xce54d4a08, 0x4d6c2ec081, 0xce54d4a08, 0x7654d3a08,
   0x436c2ec081, 0xce54d4a08, 0xce54d4a08, 0x4aec2f4081, 0x1aec2f4081, 0x8d54d5808, 0x1aec2f4081, 0x7154d3808, 0x8d54d5808, 0x8d54d5808, 0x8d54d5808, 0x8d54d5808,
   0xd154d3808, 0x8d54d5808, 0x8d54d5808, 0x31b2bae0409, 0x386175c081, 0x298e68e8409, 0x330c71d081, 0x2c2f5ce0409, 0x52ccb9c081, 0x2c2f5ce0409, 0x384d75c081, 0x4a4c75c081,
   0x8d3b2a608, 0x15a95b508049, 0x216ecce8409, 0x296ec8e8409, 0x338d91d081, 0x29d2bce0409, 0x29d2bce0409, 0x336535c081, 0x29d2bce0409, 0x18e535c081, 0x29d2bce0409, 0x29d2bce0409,
   0x336535c081, 0x52e539c081, 0x336535c081, 0x8d28da808, 0x2c3ac8e8409, 0x18e991d081, 0x6ae991d081, 0x8ea8da808, 0x6a6991d081, 0xce28daa08, 0x686991d081, 0x9528da808,
   0x8d28da808, 0x6a5991d081, 0x6a5991d081, 0xce28daa08, 0xae28daa08, 0xae28daa08, 0x5c4d91d081, 0x9528da808, 0x5c4d91d081, 0x8d28da808, 0x8d28da808, 0x6a5991d081,
   0x6a5991d081, 0x9aa8da808, 0x8ea8da808, 0xcea8da808, 0x9528da808, 0xd528da808, 0x8d28da808, 0xad28da808] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_10 : checkChunk 5 10 10
  [0x319638e8409, 0x1b2c31d081, 0x632c31d081, 0x59eb1aa08, 0x1d6c31e081, 0x8d6b1aa08, 0x1aec31d081, 0x996b1aa08, 0x8d6b1aa08, 0x1b1c31d081, 0x99ab1aa08, 0x531c31d081,
   0x99ab1aa08, 0xd1ab1aa08, 0x5d1d31d081, 0x992b1aa08, 0x635c31e081, 0x8d2b1aa08, 0x8d2b1aa08, 0x6aec31d081, 0x1d5c31e081, 0x99ab1aa08, 0xb1ab1aa08, 0xd1ab1aa08,
   0x992b1aa08, 0x992b1aa08, 0x8d2b1aa08, 0x8d2b1aa08, 0x1d3531d081, 0x533531d081, 0x55d89a808, 0x18f531d081, 0x52f531d081, 0x4ed89a808, 0x55d89a808, 0x99d89a808,
   0x55d89a808, 0x531d31d081, 0x59d89a808, 0x99d89a808, 0x58dd31d081, 0x5ad89a808, 0x52dd31d081, 0x52dd31d081, 0x4ed89a808, 0x8ed89a808, 0x8ed89a808, 0x695d31e081,
   0x55d89a808, 0x99d89a808, 0x99d89a808, 0x95d89a808, 0x99d89a808, 0x99d89a808, 0x533531d081, 0x333531d081, 0x51c69a808, 0x1d3531d081, 0x51c69a808, 0xb1c69a808,
   0x51c69a808, 0x18f531d081, 0x56469aa08, 0xba469aa08, 0x5a469aa08, 0x52f531d081, 0x52c69a808, 0x52c69a808, 0xd2c69a808, 0xb1c69a808, 0x51c69a808, 0x51c69a808,
   0xb1c69a808, 0x51c69a808, 0x51c69a808, 0xb9c69a808, 0x59c69a808, 0xd6469aa08, 0x56469aa08, 0xba469aa08, 0xba469aa08, 0x5a469aa08, 0xd2c69a808, 0xd2c69a808,
   0xd2c69a808, 0xb3669a808, 0xb3669a808, 0xb1c69a808, 0xb1c69a808, 0x51c69a808, 0xb1c69a808, 0x51c69a808, 0x1636a4688049, 0x2991dd18409, 0xcaf4958409, 0x1636a4688049,
   0x21aecb18409, 0x21aecb18409, 0x334b963081, 0xae3965680249, 0xd54e5888049, 0x1ab8eb888049, 0x21ce5d58409, 0x298e5958409, 0x330cb2b081, 0x352e5998409, 0x330cb2b081, 0x352e5998409,
   0x564cb2b081, 0x564cb2b081, 0x6a476c408, 0xd54e5888049, 0x1134e3888049, 0xeb9cb18409, 0x1ab8eb888049, 0xd91db18409, 0x2991dd18409, 0x19a1bab081, 0x3531db18409, 0x1b21b63081,
   0x3531db18409, 0x3a61b63081, 0x5661ba3081, 0x6a476c408, 0xcd1dd58409, 0x19a1bab081, 0x2991dd18409, 0x2991dd18409, 0x1b21b63081, 0x5661ba3081, 0x5661ba3081, 0x6aa72c408,
   0x1b21b63081, 0x3531db18409, 0x1b21b63081, 0x5721ba3081, 0x6a276c408, 0x2c31dd58409, 0x3861bab081, 0x5661ba3081, 0x5661ba3081, 0x6a276c408, 0x3861bab081, 0xd1a71d408,
   0x6a61b63081, 0x3a61b63081, 0xd1a71d408, 0x89a71c408, 0x89a71c408, 0x11da9b888049, 0xcb5c958409, 0xe5a9c688049, 0x21b9cb18409, 0x21b9cb18409, 0x19b9cb18409, 0x3323363081,
   0x31b66958409, 0x3a4cb33081, 0x564cb2b081, 0xca275c408, 0x33366958409, 0x330cb2b081, 0x530cb2b081, 0xca275c408, 0x564cb2b081, 0xd1a71d408, 0x6a4cb33081, 0xd1a71d408,
   0x89a71c408, 0x3435c958409, 0x196992b081, 0x386992b081, 0xca58dd408, 0x196992b081, 0x3435c958409, 0x196992b081, 0x676992b081, 0x8aa8dd408, 0x386992b081, 0x666992b081,
   0xca28dd408, 0x95a95e408, 0x686992b081, 0x95a95e408, 0x89a95d408, 0xeb66958409, 0x386992b081, 0x666992b081, 0x4e44dc408, 0x1d29d2b081, 0x1729d2b081, 0x4e44dc408,
   0x686992b081, 0x55c55c408, 0x666992b081, 0x51c55d408, 0xb1c55d408, 0x585992b081, 0x4e54dc408, 0x6a59933081, 0x6a59933081, 0x4e54dc408, 0xce54dc408, 0xce54dc408,
   0x4e54dc408, 0x5719b2b081, 0x5654dc408, 0x6b19b33081, 0x4e54dc408, 0xce54dc408, 0x585992b081, 0x51d51d408, 0x565992b081, 0x565992b081, 0x51d51d408, 0xd1d51d408,
   0xd1d51d408, 0xd1d51d408, 0xd1d51d408, 0xd1d51d408, 0x99d51c408, 0x99d51c408, 0x1636a4688049, 0xd91db18409, 0x1991db18409, 0x3323363081, 0xd91db18409, 0x1b23363081,
   0x2991dd18409, 0x1991db18409, 0x3323363081, 0x53233a3081, 0x3323363081, 0x6aab23408, 0xeb5cd18409, 0xeb5cd18409, 0x1b23363081, 0x19b5cd18409, 0x1b23363081, 0x3323363081,
   0x53233a3081, 0x89bb2b408, 0xdcf4b18409, 0x1b1e363081, 0x21aecb18409, 0x1b1e363081, 0x435d363081, 0x435d363081, 0x6add23408, 0x1b1e363081, 0x4b9e363081, 0x72ab23408,
   0x4b9e363081, 0x1b1e363081, 0x6aab23408, 0x435d363081, 0x531d3a3081, 0x435d363081, 0x772d23408, 0x6aab23408, 0x89ab2b408, 0xa9ab23408] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_20 : checkChunk 5 20 10
  [0x21b83ac2409, 0x3869718481, 0x216c4ac2409, 0x330c718481, 0x52cd918481, 0x564d6e0481, 0xce3a2c688, 0x135ce58d0049, 0xd61c702409, 0x2971d702409, 0x1b21758481, 0x56616e0481,
   0x76462c688, 0x1ae1b58481, 0x76462c688, 0x56616e0481, 0x7ac62c688, 0x3a61758481, 0xd5c61e888, 0xb1c61d888, 0x21b83ac2409, 0x21b83ac2409, 0x332c318481, 0x17252e0481,
   0x29903cc2409, 0x3325358481, 0x3325358481, 0xcc40dd888, 0x7ad8f3888, 0x435c358481, 0x8ed8dd888, 0x8ed8dd888, 0x175c328481, 0x7758f3888, 0x8f58dd888, 0x8eeade888,
   0xd658e3a88, 0xce58dea88, 0xce58dea88, 0x584e6e8481, 0xce4a1ca88, 0x530d6e0481, 0xcecc1d888, 0xd1c61d888, 0xd5c61e888, 0x1b216e0481, 0x8ed81d888, 0xce581ea88,
   0x99d81d888, 0x46696e0481, 0xce581ea88, 0xce581ea88, 0x9ad81d888, 0x8ed81d888, 0x68696e8481, 0x95d81e888, 0xb9e81d888, 0xd5d81e888, 0xce581ea88, 0x7ad8e3c88,
   0x8f6b1ca88, 0x1aec2f0481, 0x99eb1ca88, 0x99eb1ca88, 0x99eb1ca88, 0x8f6b1ca88, 0x7ad725688, 0x436c2e8481, 0x8f6b1ca88, 0xaf6b1ca88, 0x99eb1ca88, 0xb1eb1ea88,
   0xaf6b1ca88, 0xba475cc88, 0xb3671ea88, 0xb3671ea88, 0xb3671ea88, 0xb3671ea88, 0xb1e71ea88, 0xb1e71ea88, 0xb9e71ca88, 0x330c718481, 0x764c33a88, 0x384d718481,
   0x764c33a88, 0x530c718481, 0x7aca2b888, 0x584d718481, 0xd5cc2b888, 0xb1ca33888] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_30 : checkChunk 5 30 10
  [0x317448c2409, 0x3325358481, 0x52e5398481, 0x745123a88, 0x18e5358481, 0x52e5398481, 0x745123a88, 0x18dd318481, 0x943133a88, 0x42dc358481, 0x42dc358481, 0x943133a88,
   0xb03123a88, 0xb03123a88, 0x29918c1a409, 0x320b903481, 0x320b903481, 0x29918c1a409, 0x380b903481, 0x420b943481, 0xce4a2c688, 0x15c72cad0049, 0xb8e081a409, 0x3196081a409,
   0x1a21b43481, 0x5621b83481, 0x8ed835688, 0x5661b83481, 0xce5825688, 0x6a61b43481, 0x7ad825688, 0xced825688, 0xb8e081a409, 0xb8e081a409, 0x1619903481, 0x3196081a409,
   0x1a21b43481, 0x5621b83481, 0x8ed835688, 0x1b21b43481, 0x8ed835688, 0x6a61b43481, 0x7ad825688, 0xced825688, 0x5819903481, 0x97382e688, 0x1a19903481, 0x4a19943481,
   0x97382e688, 0x8eb835688, 0xae3825688, 0x9ab835688, 0x1b19b03481, 0x9ab835688, 0x8eb835688, 0x5859903481, 0x9ab835688, 0x8eb835688, 0xceb825688, 0xd63826688,
   0xd63826688, 0xd63826688, 0x29c1c81a409, 0x322b303481, 0x21a1ca1a409, 0x182b303481, 0x4233343481, 0x4233343481, 0x8c312c688, 0x6a59903481, 0xced825688, 0xceb825688,
   0x6a59903481, 0x775826688, 0xceb825688, 0xd63826688, 0xd63826688, 0x1969903481, 0xcedc25688, 0x72ea26688, 0x736a26688, 0x1d59903481, 0xcedc25688, 0xaf3a26688,
   0xd2ba26688, 0xceba26688, 0xae6a26688, 0x3869903481, 0x72d625688, 0xd2d625688, 0x72d625688, 0x7ad625688, 0xb36625688, 0xd65626688, 0xb36625688, 0xb36625688,
   0xb36625688, 0xd2c62e688, 0xb36625688, 0xba6625688, 0xba6625688, 0xba6625688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_40 : checkChunk 5 40 10
  [0x3190511a409, 0x3223223481, 0x5223223481, 0xcc416c688, 0x521d223481, 0x94316c688, 0x421d223481, 0x521d223481, 0x94316c688, 0x8c316c688, 0xcc316c688, 0x5223223481,
   0x3223223481, 0x74416c688, 0x1625223481, 0xcc416c688, 0xac4174688, 0xcc416c688, 0x322b223481, 0x74616c688, 0x162e223481, 0x8c616c688, 0x8c616c688, 0x78616c688,
   0xd4316c688, 0xd4316c688, 0x8c316c688, 0xac3174688, 0x98316c688, 0xb83174688, 0xcc416c688, 0x21a5cb18409, 0x386992b081, 0x52ccb9c081, 0x564d9a3081, 0x8c9b29610,
   0x1ae1b5c081, 0x35c36b210, 0x5661ba3081, 0xccc34c610, 0x3a61b63081, 0x74c34c610, 0xacc34c610, 0x21ba3ae0409, 0x21ba3ae0409, 0x3323363081, 0x1725363081, 0x29d2bce0409,
   0x3323363081, 0x3323363081, 0x66464c610, 0x2eb861610, 0x435c3ab081, 0x86b84d610, 0x86b84d610, 0x175c32b081, 0x2eb861610, 0x86b84d610, 0xc6b84d610, 0x35b869810,
   0x85b84b810, 0xa5b84b810] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_50 : checkChunk 5 50 10
  [0x7652cba10, 0xce52cca10, 0x1aec2f4081, 0x70d2cb810, 0x8cd2cd810, 0xd0d2cb810, 0x8cd2cd810, 0x76564c610, 0x436c2ec081, 0x66564c610, 0xc6564c610, 0xd1d64d810,
   0x85d64d810, 0x85d64d810, 0xb1c64d810, 0xa5c64d810, 0xa5c64d810, 0xd2c64d610, 0xc6c64c610, 0xb1c64d810, 0xb1c64d810, 0xb1c64d810, 0x330c71d081, 0x8cbb29610,
   0x384d75c081, 0x959759810, 0x530c71d081, 0xce1961610, 0x584d79c081, 0x709721610, 0x8c9b29610] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_60 : checkChunk 5 60 10
  [0x5661ba3081, 0x66176c210, 0x6a61b63081, 0xd1971d210, 0x85971c210, 0x1b21b63081, 0x2e336c210, 0x6a61b63081, 0x31b323210, 0xb1b323210, 0x2e336c210, 0x1b19b63081,
   0x363363210, 0xae3374210, 0x585992b081, 0x2eb32c210, 0x8eb32c210, 0x8eb32c210, 0xb1b323210, 0x95b32b210, 0x95b32b210] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_70 : checkChunk 5 70 10
  [0x21b84b03409, 0x5871928681, 0x29905d03409, 0x538d9a0681, 0x530eba0681, 0x584e928681, 0x9498298d0, 0x146d28b1a049, 0xe825943409, 0x31966943409, 0x1b21b60681, 0x6a61b60681,
   0x36422c2d0, 0x1b21b60681, 0x36422c2d0, 0x6a61b60681, 0xd4c20e8d0, 0x6a61b60681, 0xd4c20e8d0, 0xb0c20d8d0, 0x21b84b03409, 0x29c2cd03409, 0x53253a0681, 0x19663a8681,
   0x31b44943409, 0x53253a0681, 0x53253a0681, 0xc4404d8d0, 0x584e928681, 0xc64a0cad0, 0x530cb28681, 0xd4c20e8d0, 0xd0c20d8d0, 0xd4c20e8d0, 0x634d960681, 0xd4cc298d0,
   0x6a4e960681, 0xd61821ad0, 0x530eba0681, 0xd61821ad0, 0x6a4e960681, 0xd09a298d0, 0xb09a318d0, 0x31905b03409, 0x53253a0681, 0x53253a0681, 0x941131ad0, 0x1b2e3a0681,
   0x436e3a0681, 0x3440698d0, 0x1b2e3a0681, 0x3050718d0, 0x622e225681, 0x436e3a0681, 0x3850718d0, 0xd05061ad0, 0xd05061ad0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_80 : checkChunk 5 80 10
  [0x21b60c23409, 0x520cb84681, 0x520cb84681, 0x29d28c23409, 0x580eb84681, 0x520cb84681, 0x869a2c2d0, 0x1a517511a049, 0xcb28a23409, 0x31b28a23409, 0x1a21b44681, 0x6a21b44681,
   0x8698352d0, 0xeba0a23409, 0xeba0a23409, 0x1821b44681, 0x31b60163409, 0x1c29d84681, 0x4a29d84681, 0x36422c2d0, 0x4a29d84681, 0x32d2252d0, 0x1c29d84681, 0x4c29d84681,
   0x3a52342d0, 0xd2d2252d0, 0xd2d2252d0, 0x21c25a23409, 0x5225384681, 0x29c25c23409, 0x1825344681, 0x5225384681, 0x4234344681, 0x84112c2d0] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_90 : checkChunk 5 90 10
  [0x3975718281, 0xce3a2c650, 0x3b26758281, 0xce4a2c650, 0xceca2c650, 0xd5cc2b850, 0x2e8238c1409, 0x312c718281, 0x6adcb18281, 0x97382e650, 0xae3825650, 0x9ab835650,
   0xceb825650, 0xd5b82b850, 0x3bae918281, 0x57b58e0281, 0x8c312c650, 0x94312c650, 0x6ade918281, 0x94312c650, 0xac3134650, 0xced825650, 0xd5d823a50] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_100 : checkChunk 5 100 10
  [0x8f5c34650, 0x9aba2c650, 0xceba2c650, 0xd5bc2cc50, 0x6adeb60281, 0x94316c650, 0xcc316c650, 0x7450f4a50, 0xcc50dca50, 0xd440dca50, 0xac40dca50, 0xac40dca50,
   0x3c2c784281, 0x8ed81d850, 0x95b82b850, 0x6a1cb44281, 0x95b82b850, 0xaf3835850, 0x34728621409, 0x3825744281, 0x6a1cd05281, 0x99ba2b850, 0xceba2e850, 0x5823ac4281,
   0x5823ac4281, 0x62c635850, 0x5c23cc5281, 0x7ad635850, 0xd1d61d850, 0xd5c61e850, 0xb9c61d850, 0xb9c61d850, 0x6a2c6c4281, 0x7440eb850, 0x6a2c6c4281, 0x7440eb850,
   0xac40dd850, 0xac40dd850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_5_110 : checkChunk 5 110 9
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_5  : ∀ bs ∈ enumerate 5 (outerLines 5) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 5 6 (outerLines 5) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 5).length = 119 := by decide +kernel
  exact (range_join (left := 60) (right := 59)
      (range_join (left := 30) (right := 30)
      (range_join (left := 10) (right := 20)
      (range_checked checked_5_0)
      (range_join (left := 10) (right := 10)
      (range_checked checked_5_10)
      (range_checked checked_5_20)))
      (range_join (left := 10) (right := 20)
      (range_checked checked_5_30)
      (range_join (left := 10) (right := 10)
      (range_checked checked_5_40)
      (range_checked checked_5_50))))
      (range_join (left := 30) (right := 29)
      (range_join (left := 10) (right := 20)
      (range_checked checked_5_60)
      (range_join (left := 10) (right := 10)
      (range_checked checked_5_70)
      (range_checked checked_5_80)))
      (range_join (left := 10) (right := 19)
      (range_checked checked_5_90)
      (range_join (left := 10) (right := 9)
      (range_checked checked_5_100)
      (range_checked checked_5_110)))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 5).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_0 : checkChunk 6 0 12
  [0x2e58c2049, 0x10bae0409, 0x31bb02049, 0x31bb02049, 0x10b760409, 0x14c728409, 0x161760409, 0x2c2cc081, 0x4aeb880249, 0x31d702049, 0xa5c742049, 0x1632e0409,
   0x10b2e0409, 0x19a5c401, 0x14c8e8409, 0x1985d081, 0x1618e8409, 0x2965c081, 0x1a98e8409, 0x1c25c081, 0x2525c081, 0x3b23050] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_12 : checkChunk 6 12 12
  [0x72cad0049, 0x8ed8d0049, 0x10db18409, 0x65958409, 0xae4ad0049, 0x14c958409, 0x14c958409, 0x19863081, 0xd90b081, 0x131b18409, 0xd90b081, 0x2b90b081,
   0x476c650, 0xe9b18409, 0x1c30b081, 0x2b30b081, 0x2b30b081, 0x672c650, 0x1c30b081, 0x3d6c650, 0x3530b081, 0x1d30b081, 0x3d6c650, 0x476c650,
   0x676c650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_24 : checkChunk 6 24 12
  [0x10db02609, 0x2c3284c1, 0x74942609, 0x14c942609, 0x2906c4c1, 0x298654c1, 0x2c26c4c1, 0x671c088, 0x95d710049, 0x6cb02609, 0x18cb02609, 0xd10d4c1,
   0x3510d4c1, 0x3b23088, 0xd90d4c1, 0x3b23088, 0x3530d4c1, 0x3d63088, 0x3530d4c1, 0x6ae3088, 0x58e3088] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_36 : checkChunk 6 36 12
  [0x10da22609, 0x14ec22609, 0x291a14c1, 0xc1294c1, 0x18da22609, 0x291294c1, 0x291294c1, 0x6620688] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_48 : checkChunk 6 48 12
  [0x10d318409, 0x1c30b081, 0x105303409, 0x11d318409, 0x29860681, 0x2965c081, 0x2b263081, 0x671c050, 0x31d702049, 0x5c858409, 0xec858409, 0xd908681,
   0x35908681, 0x3b23a50, 0xd70d081, 0x3b23050, 0x2b30b081, 0x3d63050, 0x1d30b081, 0x6ae3050, 0x58e3050] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_60 : checkChunk 6 60 12
  [0x10db18409, 0x10db18409, 0x19919081, 0xb929081, 0x14c958409, 0x19919081, 0x19919081, 0x6620650] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_72 : checkChunk 6 72 12
  [0x291a1681, 0x671c050, 0x2906c681, 0x2c06c681, 0x6725050, 0x6cb03409, 0xc14c681] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_6_84 : checkChunk 6 84 11
  [0xc129681, 0x21161681, 0x4618850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_6  : ∀ bs ∈ enumerate 6 (outerLines 6) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 6 6 (outerLines 6) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 6).length = 95 := by decide +kernel
  exact (range_join (left := 48) (right := 47)
      (range_join (left := 24) (right := 24)
      (range_join (left := 12) (right := 12)
      (range_checked checked_6_0)
      (range_checked checked_6_12))
      (range_join (left := 12) (right := 12)
      (range_checked checked_6_24)
      (range_checked checked_6_36)))
      (range_join (left := 24) (right := 23)
      (range_join (left := 12) (right := 12)
      (range_checked checked_6_48)
      (range_checked checked_6_60))
      (range_join (left := 12) (right := 11)
      (range_checked checked_6_72)
      (range_checked checked_6_84))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 6).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_0 : checkChunk 7 0 12
  [0x2272d680249, 0x18ecac2049, 0x85cb5a009, 0x15724610249, 0x2a724680249, 0x14e48d0049, 0x6ae48d0049, 0x45c918409, 0x54c918409, 0xa16d9081, 0x10e48c2049, 0x2764680249,
   0x14ec8d0049, 0x45d918409, 0xa98d9081, 0x2acc8c2049, 0x14e48d0049, 0x359918409, 0x14e48d0049, 0x359918409, 0xb19998409, 0xa16d9081, 0xd4c918409, 0xa16d9081,
   0x1296d9081, 0xa8db088, 0x444903409, 0x45d918409, 0xd59918409, 0x886d8281, 0x10e58c2049, 0xa7ac680249, 0x14f58d0049, 0x45eb18409, 0xa1b19081, 0x4e58d0049,
   0x14e58d0049, 0x359b18409, 0xd59b18409, 0xa1719081, 0x1a9719081, 0xaae3088, 0x4c4303409] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_12 : checkChunk 7 12 12
  [0x4ec8d0049, 0x39d918409, 0x45d918409, 0xa98d9081, 0xa98d9081, 0xab1b088, 0x4ec8d0049, 0x359918409, 0xa98d9081, 0xb58d9081, 0xab1b088, 0x359918409,
   0x559918409, 0x818d9081, 0x559918409, 0xa98d9081, 0xa98d9081, 0xa11b088, 0x559918409, 0xb58d9081, 0xb58d9081, 0xab1b088, 0xa98d9081, 0xeb1b088,
   0xab1b088, 0x16a4898049, 0x854b50609, 0xa65d10609, 0xe1b2a0c1, 0x3a8c883049, 0x16a4898049, 0x351910609, 0x711950609, 0x6232a0c1, 0x761b10609, 0x6c3620c1,
   0xea2620c1, 0xb5044c8, 0x814350609, 0x6ac898049, 0x351910609, 0xca8620c1, 0xcd8620c1, 0xb5644c8, 0x351910609, 0xb91910609, 0xc22620c1, 0xd51910609,
   0xe226a0c1, 0x12a2720c1, 0xb1244c8, 0xc6c910609, 0xec2620c1, 0x1ac2620c1, 0xbb244c8, 0x1622720c1, 0xb5244c8, 0xb5244c8, 0xca8620c1, 0x6a3220c1,
   0x1aa2620c1, 0xb5044c8, 0xa14310609] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_24 : checkChunk 7 24 12
  [0x6b5898049, 0x351b10609, 0xcaa620c1, 0xcca620c1, 0xb5ac4c8, 0x351b10609, 0xd51b10609, 0xc22620c1, 0x1aa2620c1, 0xb12c4c8, 0x1ac2620c1, 0xbd2c4c8,
   0xb52c4c8, 0xea1222c1, 0x351910609, 0xc22620c1, 0xea2620c1, 0xb1644c8, 0xec2620c1, 0xbd644c8, 0xe5644c8, 0x351910609, 0xc28620c1, 0xb1644c8,
   0xbd644c8, 0xbd644c8, 0xc22620c1, 0xc22620c1, 0xb1644c8, 0xea2620c1, 0xe1644c8, 0xb1644c8, 0xec2620c1, 0xe96c4c8, 0xbd644c8, 0xf52620c1,
   0xe96d4c8, 0xbd644c8, 0xe5644c8, 0x18ecad0049, 0x874b42609, 0x1ae48d0049, 0x329942609, 0x6a9902609, 0x503204c1, 0xab080a609, 0x354c813049, 0x2a9902609,
   0x329942609, 0xd0b014c1, 0xe1b014c1, 0xab1b088, 0x681222609, 0xab1902609, 0xd09014c1, 0xb31982609, 0xe89014c1, 0xa74902609, 0xe89014c1, 0x1509014c1,
   0xa11b088, 0x1a99014c1, 0xbb1c088, 0x1a99014c1, 0xeb1b088, 0xab1b088, 0x371902609, 0xd03084c1] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_36 : checkChunk 7 36 12
  [0x371902609, 0xd09084c1, 0xd61b02609, 0xe03084c1, 0x1103484c1, 0xa124688, 0x361b02609, 0xd0d614c1, 0xd61b02609, 0xe89614c1, 0x1909614c1, 0xa123088,
   0xf0b214c1, 0xd0b214c1, 0xa123088, 0xf0b214c1, 0xa163088, 0xf0b214c1, 0xc0e3088, 0xd0b214c1, 0xa0e3088, 0xa0e3088, 0x8b0a0a609, 0x35901a809,
   0xd11014c1, 0x94e01a809, 0xd41414c1, 0xe11014c1, 0x1a204298, 0x29901a809, 0x89901a809, 0xd09014c1, 0x95901a809, 0xe89014c1, 0x1509014c1, 0x1a304298,
   0x9a901a809, 0xf59014c1, 0x1959014c1, 0x1ab04298, 0x1a99014c1, 0x1d304298, 0x2a304298, 0xd51214c1] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_48 : checkChunk 7 48 12
  [0x299a1a809, 0xd0b014c1, 0xe0b014c1, 0x1a164298, 0xd0b014c1, 0xd0b014c1, 0x1a164298, 0xe0b014c1, 0x1c165298, 0xd0b014c1, 0x1a164298, 0x1a164298,
   0xe91214c1, 0x1a204298, 0xf0b214c1, 0x1a344298, 0xf0b214c1, 0x1e344298, 0x1a344298, 0xd41614c1, 0x99d5a809, 0xd0d614c1, 0xd0b614c1, 0xd0b614c1,
   0x1a16c298, 0x1a32c298, 0xd0b614c1, 0x1a16c298, 0xd0d614c1, 0x1a1ac298, 0x1a12c298, 0x1a12c298] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_60 : checkChunk 7 60 12
  [0x23d2d0d0249, 0x1ae48c2049, 0x20cc8c2049, 0x572811a049, 0x172811a049, 0x359918409, 0xb19998409, 0xb19998409, 0xa16d9081, 0xe9721081, 0x1296d9081, 0x118db050,
   0x5c648c2049, 0x41c318409, 0x663511a049, 0x359918409, 0xb99918409, 0x559918409, 0x818d9081, 0xd59918409, 0xa98d9081, 0x1298d9081, 0xa98d9081, 0x1111b050,
   0x6a658c2049, 0x41c318409, 0x50ee8c2c49, 0x359b18409, 0xd59b18409, 0x559b18409, 0x81919081, 0xa1c318409, 0x98848681] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_72 : checkChunk 7 72 12
  [0xb99918409, 0x81919081, 0xb99918409, 0x81b19081, 0x141719081, 0x81719081, 0x110e3050, 0x58e80e2049, 0x359918409, 0x42c6c8409, 0x999b58409, 0x559918409,
   0x818d9081, 0x1198e9081, 0x998e1081, 0x133042d0, 0x12b959081, 0xab919081, 0x13b042d0, 0x233052d0, 0x133042d0, 0xb99918409, 0x81719081, 0xb99918409,
   0x81b19081, 0xc1721081, 0x81719081, 0x131642d0, 0x159ae1081, 0x133442d0, 0x2b3442d0, 0x133442d0, 0xd59b18409, 0x81761081] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_84 : checkChunk 7 84 12
  [0xd59b18409, 0x81d61081, 0xc1761081, 0x81761081, 0x1316c2d0, 0x1416e1081, 0x1322c2d0, 0x141ae1081, 0x1316c2d0, 0x141ae1081, 0x131ac2d0, 0x3312c2d0,
   0x1312c2d0, 0x6b3011a049, 0x46c903409, 0x874b43409, 0xa1101681, 0xb31983409, 0x529943409, 0xa8901681, 0x118941681, 0x98901681, 0x1111b050, 0xaf1903409,
   0x99101681, 0x4c5223409, 0xaf1903409, 0x98b01681, 0xb31983409, 0xa0b01681, 0x158b01681, 0x11163050, 0xa0718281, 0x158b01681, 0x98b01681, 0x110e3050,
   0x160b01681, 0xa0b01681, 0x140e3050, 0x170b01681, 0xb0b01681, 0x110e3050, 0x190e4050, 0x110e3050, 0xa74903409, 0xa9121681, 0x159121681, 0x110dc050] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_96 : checkChunk 7 96 12
  [0xd61b03409, 0xb0b21681, 0x158b21681, 0x1115c050, 0x170b21681, 0xb0b21681, 0x150dc050, 0x190e4050, 0x110dc050, 0xae1023409, 0x99101681, 0xa65023409,
   0xa1101681, 0x119141681, 0x11603850, 0xd4e023409, 0xac141681, 0x15c181681, 0x11a03850, 0x161101681, 0x15603850, 0x29603850, 0x98b01681, 0x118b41681,
   0x98b01681, 0x108c3850, 0x160b01681, 0xa0b01681, 0x158c3850, 0x198c5850, 0x118c3850, 0x119141681, 0x1181b850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_7_108 : checkChunk 7 108 11
  [0x98d41681, 0x118d41681, 0x1115b850, 0x110db850, 0x290db850, 0x110db850, 0x1a1129681, 0x15603850, 0x29603850, 0x1191a9681, 0x1162b850, 0x88c6c681,
   0x110eb850, 0x2981b850, 0x1115b850, 0x1119b850] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_7  : ∀ bs ∈ enumerate 7 (outerLines 7) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 7 6 (outerLines 7) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 7).length = 119 := by decide +kernel
  exact (range_join (left := 60) (right := 59)
      (range_join (left := 24) (right := 36)
      (range_join (left := 12) (right := 12)
      (range_checked checked_7_0)
      (range_checked checked_7_12))
      (range_join (left := 12) (right := 24)
      (range_checked checked_7_24)
      (range_join (left := 12) (right := 12)
      (range_checked checked_7_36)
      (range_checked checked_7_48))))
      (range_join (left := 24) (right := 35)
      (range_join (left := 12) (right := 12)
      (range_checked checked_7_60)
      (range_checked checked_7_72))
      (range_join (left := 12) (right := 23)
      (range_checked checked_7_84)
      (range_join (left := 12) (right := 11)
      (range_checked checked_7_96)
      (range_checked checked_7_108)))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 7).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_8_0 : checkChunk 8 0 16
  [0x5a6260124a, 0xb6c610249, 0xd6c680249, 0x6d8c2049, 0xd61680289, 0x1758d0049, 0x1ad8d0049, 0x1ad8d0049, 0x24858409, 0xb6a8c0249, 0x16d518049, 0x1ad518049,
   0xdaa0609, 0x75710089, 0xeaa0609, 0xdaa0609, 0xdaa0609, 0x59110c1, 0x16d6a0049, 0x24850609] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_8_16 : checkChunk 8 16 16
  [0x2c850609, 0x590a0c1, 0x35850609, 0x5b0a0c1, 0x5b0a0c1, 0x6b0a0c1, 0xd69518, 0x2c842609, 0x5a0c4c1] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_8_32 : checkChunk 8 32 16
  [0x2805a809, 0x5a214c1, 0x6a214c1, 0xd6c298, 0x24858409] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_8_48 : checkChunk 8 48 16
  [] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_8_64 : checkChunk 8 64 15
  [0x829681] = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profile_8  : ∀ bs ∈ enumerate 8 (outerLines 8) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  intro bs hb hbound
  obtain ⟨node,hn,hbs⟩ := frontier_complete 8 6 (outerLines 8) [] 0 bs hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hn
  have hlen : (roots 8).length = 79 := by decide +kernel
  exact (range_join (left := 32) (right := 47)
      (range_join (left := 16) (right := 16)
      (range_checked checked_8_0)
      (range_checked checked_8_16))
      (range_join (left := 16) (right := 31)
      (range_checked checked_8_32)
      (range_join (left := 16) (right := 15)
      (range_checked checked_8_48)
      (range_checked checked_8_64))))
    j hj (Nat.zero_le _) (by
      have hj' : j < (roots 8).length := hj
      rw [hlen] at hj'
      exact hj') bs hbs hbound

private theorem all_profiles (i : Nat) (hlo : 0 < i) (hhi : i ≤ 8) :
    ∀ bs ∈ enumerate i (outerLines i) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs) := by
  interval_cases i
  · exact profile_1
  · exact profile_2
  · exact profile_3
  · exact profile_4
  · exact profile_5
  · exact profile_6
  · exact profile_7
  · exact profile_8

private theorem finish (hvOrbit : OrbitValid)
    (h : ∀ i, 0 < i → i ≤ 8 → ∀ bs ∈ enumerate i (outerLines i) [] 0,
      (∀ m ∈ bs, m < 4096) → Result (stateOf12 bs)) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  intro S hlarge hsize hlin hcov hmin hsup hcost
  change (∃ A ∈ S, 3 ≤ (A ∩ outer).card) at hlarge
  change (∀ A ∈ S, cone ∉ A ∧ 2 ≤ (A ∩ outer).card ∧
    (A ∩ frame).card ≤ 1 ∧ A.card ≤ 5) at hsize
  change (∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∈ A) at hcov
  change (∀ x ∈ outer, ∃ A ∈ S, 3 ≤ A.card ∧ x ∈ A) at hsup
  let J := (S.image (fun A => A ∩ outer)).filter (fun A => 3 ≤ A.card)
  have hJ : J.Nonempty := by
    obtain ⟨A,ha,hA⟩ := hlarge
    exact ⟨A ∩ outer, mem_filter.mpr ⟨mem_image_of_mem _ ha,hA⟩⟩
  have hJshape : ∀ A ∈ J, A ⊆ outer ∧ 3 ≤ A.card ∧ A.card ≤ 5 := by
    intro A ha
    obtain ⟨hmem,h3⟩ := mem_filter.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hmem
    exact ⟨inter_subset_right,h3,(card_le_card inter_subset_left).trans (hsize B hB).2.2.2⟩
  have hJlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A ha B hb hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨V,hV,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (hlin U hU V hV (fun heq => hne (congrArg (fun X => X ∩ outer) heq)))
  obtain ⟨i,hi,e,he,hnorm⟩ := normalize J hJshape hJlin
  have hi0 : 0 < i := by
    by_contra! h
    have hzero : i = 0 := by omega
    rw [hzero] at hnorm
    have hemp : stateOf12 (profiles[0]?.getD []) = ∅ := by simp [stateOf12,profiles]
    rw [hemp] at hnorm
    exact (hJ.image _).ne_empty hnorm.symm
  have hi8 : i ≤ 8 := by
    have hn : profiles.length = 9 := rfl
    omega
  apply pullback he S
  let S' := S.image (map e.toEmbedding)
  have hs (A : Block) (ha : A ∈ S') :
      cone ∉ A ∧ 2 ≤ (A ∩ outer).card ∧ (A ∩ frame).card ≤ 1 ∧ A.card ≤ 5 := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,ho,hf,hcard⟩ := hsize B hB
    refine ⟨?_,?_,?_,by simpa using hcard⟩
    · intro hx
      obtain ⟨y,hy,hyc⟩ := mem_map.mp hx
      exact hn ((respects_cone he y).mp hyc ▸ hy)
    · simpa [map_keep_inter (respects_outer he)] using ho
    · simpa [map_keep_inter (respects_frame he)] using hf
  have hl (A : Block) (ha : A ∈ S') (B : Block) (hb : B ∈ S') (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact hlin U hU V hV (fun eq => hne (congrArg _ eq))
  have hcov' : ∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ A ∈ S', x ∈ A ∧ y ∈ A := by
    intro x hx y hy hxy
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨A,ha,hu,hv⟩ := hcov u ((respects_outer he u).mp hx)
      v ((respects_outer he v).mp hy) (fun eq => hxy (congrArg e eq))
    exact ⟨A.map e.toEmbedding,mem_image_of_mem _ ha,mem_map_equiv.mpr hu,
      mem_map_equiv.mpr hv⟩
  obtain ⟨label,hlabel,hbound⟩ := reconstruct hi ((largePart S e he).trans hnorm.symm).symm
    (fun A ha => ⟨(hs A ha).1,(hs A ha).2.1,(hs A ha).2.2.1⟩) hl hcov'
  have hcount : (S'.filter fun A => 3 ≤ A.card).card =
      (S.filter fun A => 3 ≤ A.card).card := by
    rw [show (S'.filter fun A => 3 ≤ A.card) =
        (S.filter fun A => 3 ≤ A.card).image (map e.toEmbedding) from by
      ext A
      simp only [S',mem_image,mem_filter]
      constructor
      · rintro ⟨⟨B,hB,rfl⟩,hh⟩
        exact ⟨B,⟨hB,by simpa using hh⟩,rfl⟩
      · rintro ⟨B,⟨hB,hh⟩,rfl⟩
        exact ⟨⟨B,hB,rfl⟩,by simpa using hh⟩]
    exact card_image_of_injective _ (map_injective _)
  have hvalid : SpaceValid (innerLines i label) := by
    change let T := stateOf12 (innerLines i label)
      (∀ A ∈ T, A.card ≤ 5) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (4 ≤ (T.filter fun A => 3 ≤ A.card).card) ∧
      (∀ x ∈ outer, ∃ A ∈ T, 3 ≤ A.card ∧ x ∈ A) ∧
      (∑ A ∈ T, (A.card.choose 2 - 1)) ≤ 21
    dsimp only
    rw [hlabel]
    refine ⟨fun A ha => (hs A ha).2.2.2,hl,by rwa [hcount],?_,?_⟩
    · intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      obtain ⟨A,ha,hAc,hy⟩ := hsup y ((respects_outer he y).mp hx)
      exact ⟨A.map e.toEmbedding,mem_image_of_mem _ ha,by simpa using hAc,
        mem_map_equiv.mpr hy⟩
    · change (∑ A ∈ S.image (map e.toEmbedding), (A.card.choose 2 - 1)) ≤ 21
      rw [sum_image (fun _ _ _ _ h => map_injective _ h)]
      simpa using hcost
  rw [← hlabel]
  obtain ⟨f,b,hf,hb,hk⟩ := minimal_key hvOrbit hi hi0 label
  apply pullback hf
  rw [← hb]
  exact search_sound hvOrbit hi hi0 b (affected_valid hf _ _ hb hvalid) hk (h i hi0 hi8)


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_0 : orbitChunk 1 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_1 : orbitChunk 1 256 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_2 : orbitChunk 1 512 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_3 : orbitChunk 1 768 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_4 : orbitChunk 1 1024 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_5 : orbitChunk 1 1280 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_6 : orbitChunk 1 1536 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_7 : orbitChunk 1 1792 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_8 : orbitChunk 1 2048 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_9 : orbitChunk 1 2304 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_10 : orbitChunk 1 2560 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_11 : orbitChunk 1 2816 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_12 : orbitChunk 1 3072 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_13 : orbitChunk 1 3328 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_14 : orbitChunk 1 3584 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_15 : orbitChunk 1 3840 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_16 : orbitChunk 1 4096 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_17 : orbitChunk 1 4352 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_18 : orbitChunk 1 4608 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_19 : orbitChunk 1 4864 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_20 : orbitChunk 1 5120 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_21 : orbitChunk 1 5376 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_22 : orbitChunk 1 5632 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_23 : orbitChunk 1 5888 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_24 : orbitChunk 1 6144 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_25 : orbitChunk 1 6400 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_26 : orbitChunk 1 6656 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_27 : orbitChunk 1 6912 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_28 : orbitChunk 1 7168 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_29 : orbitChunk 1 7424 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_30 : orbitChunk 1 7680 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_1_31 : orbitChunk 1 7936 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_1 (n : Nat) (hn : n < 8192) : verifyOrbit 1 n = true := by
  let j := n / 256
  have hj : j < 32 := by dsimp [j]; omega
  have hl : j * 256 ≤ n := by dsimp [j]; omega
  have hh : n < j * 256 + 256 := by dsimp [j]; omega
  interval_cases j
  · exact verifyOrbit_of_chunk orbit_1_0 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_1 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_2 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_3 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_4 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_5 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_6 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_7 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_8 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_9 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_10 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_11 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_12 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_13 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_14 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_15 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_16 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_17 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_18 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_19 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_20 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_21 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_22 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_23 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_24 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_25 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_26 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_27 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_28 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_29 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_30 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_1_31 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_2_0 : orbitChunk 2 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_2_1 : orbitChunk 2 256 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_2_2 : orbitChunk 2 512 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_2_3 : orbitChunk 2 768 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_2 (n : Nat) (hn : n < 1024) : verifyOrbit 2 n = true := by
  let j := n / 256
  have hj : j < 4 := by dsimp [j]; omega
  have hl : j * 256 ≤ n := by dsimp [j]; omega
  have hh : n < j * 256 + 256 := by dsimp [j]; omega
  interval_cases j
  · exact verifyOrbit_of_chunk orbit_2_0 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_2_1 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_2_2 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_2_3 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_3_0 : orbitChunk 3 0 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_3 (n : Nat) (hn : n < 64) : verifyOrbit 3 n = true := by
  exact verifyOrbit_of_chunk orbit_3_0 (Nat.zero_le _) hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_0 : orbitChunk 4 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_1 : orbitChunk 4 256 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_2 : orbitChunk 4 512 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_3 : orbitChunk 4 768 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_4 : orbitChunk 4 1024 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_5 : orbitChunk 4 1280 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_6 : orbitChunk 4 1536 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_4_7 : orbitChunk 4 1792 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_4 (n : Nat) (hn : n < 2048) : verifyOrbit 4 n = true := by
  let j := n / 256
  have hj : j < 8 := by dsimp [j]; omega
  have hl : j * 256 ≤ n := by dsimp [j]; omega
  have hh : n < j * 256 + 256 := by dsimp [j]; omega
  interval_cases j
  · exact verifyOrbit_of_chunk orbit_4_0 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_1 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_2 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_3 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_4 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_5 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_6 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_4_7 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_0 : orbitChunk 5 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_1 : orbitChunk 5 256 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_2 : orbitChunk 5 512 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_3 : orbitChunk 5 768 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_4 : orbitChunk 5 1024 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_5 : orbitChunk 5 1280 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_6 : orbitChunk 5 1536 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_5_7 : orbitChunk 5 1792 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_5 (n : Nat) (hn : n < 2048) : verifyOrbit 5 n = true := by
  let j := n / 256
  have hj : j < 8 := by dsimp [j]; omega
  have hl : j * 256 ≤ n := by dsimp [j]; omega
  have hh : n < j * 256 + 256 := by dsimp [j]; omega
  interval_cases j
  · exact verifyOrbit_of_chunk orbit_5_0 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_1 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_2 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_3 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_4 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_5 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_6 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_5_7 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_6_0 : orbitChunk 6 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_6 (n : Nat) (hn : n < 256) : verifyOrbit 6 n = true := by
  exact verifyOrbit_of_chunk orbit_6_0 (Nat.zero_le _) hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_7_0 : orbitChunk 7 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_7_1 : orbitChunk 7 256 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_7 (n : Nat) (hn : n < 512) : verifyOrbit 7 n = true := by
  let j := n / 256
  have hj : j < 2 := by dsimp [j]; omega
  have hl : j * 256 ≤ n := by dsimp [j]; omega
  have hh : n < j * 256 + 256 := by dsimp [j]; omega
  interval_cases j
  · exact verifyOrbit_of_chunk orbit_7_0 (by omega) (by omega)
  · exact verifyOrbit_of_chunk orbit_7_1 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem orbit_8_0 : orbitChunk 8 0 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits_8 (n : Nat) (hn : n < 128) : verifyOrbit 8 n = true := by
  exact verifyOrbit_of_chunk orbit_8_0 (Nat.zero_le _) hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verify_orbits : OrbitValid := by
  intro i hi h0 n hn
  have hi' : i < 9 := hi
  interval_cases i
  · exact verify_orbits_1 n (show n < 8192 from hn)
  · exact verify_orbits_2 n (show n < 1024 from hn)
  · exact verify_orbits_3 n (show n < 64 from hn)
  · exact verify_orbits_4 n (show n < 2048 from hn)
  · exact verify_orbits_5 n (show n < 2048 from hn)
  · exact verify_orbits_6 n (show n < 256 from hn)
  · exact verify_orbits_7 n (show n < 512 from hn)
  · exact verify_orbits_8 n (show n < 128 from hn)

end E19SixOuter

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  E19SixOuter.finish E19SixOuter.verify_orbits E19SixOuter.all_profiles
