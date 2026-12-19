import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
/-!
Classify the lines on the seven outer points before assigning frame points.
The transition table verifies the outer profiles up to relabeling.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Blocks := Finset Block

private def frame : Block := univ.filter (fun v => v.val < 4)
private def outer : Block := univ.filter (fun v => 5 ≤ v.val)
private def cone : Point := 4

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

private def stance (i : Nat) : Nat := if i < 4 then 0 else if i = 4 then 1 else 2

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

private theorem frame_mask : encode12 frame = 15 := by decide +kernel
private theorem outer_mask : encode12 outer = 4064 := by decide +kernel

private def pairMasks (is js : List Nat) : List Nat :=
  is.flatMap fun i => (js.filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def outerPairs : List Nat := pairMasks (List.range' 5 7) (List.range' 5 7)
private def crossMasks : List Nat := pairMasks (List.range 5) (List.range' 5 7)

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

private def missing (r : Row) : List Nat :=
  crossMasks.filter (fun p => freePair r.blocks p && !r.colors.flatten.contains p)

/-- Check eight disjoint color classes and the residual cross degrees. -/
private def checkColors (blocks : List Nat) (colors : List (List Nat)) : Bool :=
  (colors.length == 8) &&
  colors.all (fun ms => pairwiseDisjoint ms 0) &&
  ([15, 17, 18, 20, 24] ++ blocks).all colors.flatten.contains &&
  (List.range 12).all (fun i => ((missing ⟨blocks, colors⟩).filter (fun m => m.testBit i)).length ≤ 4)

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
  have hx' : p.1.val < 5 := by
    simp [outer] at hx
    omega
  have hy' : 5 ≤ p.2.val := by simpa [outer] using hy
  exact mem_pairMasks (List.mem_range.mpr hx')
    (List.mem_range'_1.mpr ⟨hy', by have := p.2.isLt; omega⟩) (by omega)

private theorem outer_pair_mask {x y : Fin 12} (hx : x ∈ outer) (hy : y ∈ outer) (hxy : x < y) :
    encode12 {x,y} ∈ outerPairs := by
  have hx' : 5 ≤ x.val := by simpa [outer] using hx
  have hy' : 5 ≤ y.val := by simpa [outer] using hy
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

private theorem verifyFits {S : Finset (Finset (Fin 12))} {row : Row}
    (hcross : cross S = cross (stateOf12 row.blocks))
    (hb : ∀ m ∈ row.blocks, m < 4096)
    (hdeg : ∀ i ∈ List.range 12, ((missing row).filter (fun m => m.testBit i)).length ≤ 4) :
    Fits (cross S \ (cross S).filter (fun p => row.colors.flatten.contains (encode12 {p.1,p.2}))) 4 := by
  let mask : Fin 12 × Fin 12 → Nat := fun p => encode12 {p.1,p.2}
  let R := (cross S).filter (fun p => row.colors.flatten.contains (mask p))
  let G := cross S \ R
  have hmissing (p : Fin 12 × Fin 12) (hp : p ∈ G) : mask p ∈ missing row := by
    obtain ⟨hpc, hpR⟩ := mem_sdiff.mp hp
    have hnc : row.colors.flatten.contains (mask p) = false :=
      Bool.eq_false_iff.mpr (fun h => hpR (mem_filter.mpr ⟨hpc,h⟩))
    rw [hcross] at hpc
    obtain ⟨hx, hy, hf⟩ := cross_mem.mp hpc
    refine List.mem_filter.mpr ⟨cross_mask hx hy, ?_⟩
    rw [(mask_free hb _).mpr hf, hnc]
    rfl
  have count (f : (Fin 12 × Fin 12) → Fin 12)
      (hf : ∀ p, f p ∈ ({p.1,p.2} : Finset _)) (x : Fin 12) :
      (G.filter fun p => f p = x).card ≤ 4 := by
    let K := G.filter fun p => f p = x
    have hsub : K.image mask ⊆ ((missing row).filter (fun m => m.testBit x.val)).toFinset := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      obtain ⟨hpG, rfl⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmissing p hpG, (testBit_encode12 _ _).mpr (hf p)⟩)
    have hcard : (K.image mask).card = K.card :=
      card_image_of_injOn (fun p hp q hq => pair_encode_inj_on
        (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_sdiff.mp (mem_filter.mp hq).1).1)
    rw [← hcard]
    exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (hdeg _ (List.mem_range.mpr x.isLt)))
  exact ⟨count Prod.fst (fun _ => mem_insert_self _ _),
    count Prod.snd (fun _ => mem_insert_of_mem (mem_singleton_self _))⟩

private theorem color_sound {row : Row} (hl : row.colors.length = 8)
    (hs : ∀ ms ∈ row.colors, pairwiseDisjoint ms 0 = true) :
    ∃ c : Finset (Fin 12) → Fin 8, ∀ A B,
      encode12 A ∈ row.colors.flatten → encode12 B ∈ row.colors.flatten →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  have hex (A : Finset (Fin 12)) (hA : encode12 A ∈ row.colors.flatten) :
      ∃ k : Fin 8, encode12 A ∈ row.colors[k.val]'(hl.symm ▸ k.isLt) := by
    obtain ⟨ms, hm, hA'⟩ := List.mem_flatten.mp hA
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hl ▸ hj⟩, hA'⟩
  let c (A : Finset (Fin 12)) : Fin 8 :=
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
    encode12 A ∈ ([15,17,18,20,24] : List Nat) := by
  rcases mem_insert.mp hA with rfl | hA
  · simp [frame_mask]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    fin_cases x <;> simp [frame] at hx
    all_goals decide +kernel



private theorem color_result (blocks : List Nat) (colors : List (List Nat))
    (hb : ∀ m ∈ blocks, m < 4096) (hcheck : checkColors blocks colors = true) :
    ∃ R, R ⊆ cross (stateOf12 blocks) ∧ Fits (cross (stateOf12 blocks) \ R) 4 ∧
      ∃ c : ↑(base ∪ stateOf12 blocks ∪ crossPairs R) → Fin 8, Proper c := by
  let r : Row := ⟨blocks, colors⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hlen,hdisj⟩,hcover⟩,hdeg⟩ := hcheck
  let R := (cross (stateOf12 blocks)).filter (fun p => colors.flatten.contains (encode12 {p.1,p.2}))
  refine ⟨R, filter_subset _ _, verifyFits (row := r) rfl hb hdeg, ?_⟩
  obtain ⟨c,hc⟩ := color_sound (row := r) hlen hdisj
  have hcases (A : Block) (hA : A ∈ base ∪ stateOf12 blocks ∪ crossPairs R) :
      encode12 A ∈ colors.flatten := by
    rcases mem_union.mp hA with hA | hA
    · apply hcover
      rcases mem_union.mp hA with hA | hA
      · exact List.mem_append_left _ (base_covered A hA)
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
        have hm' := List.mem_toFinset.mp hm
        rw [encode12_decode12 (hb m hm')]
        exact List.mem_append_right _ hm'
    · obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hA
      exact List.contains_iff_mem.mp (mem_filter.mp hp).2
  exact ⟨fun A => c A.val, fun A B hne hmeet =>
    hc _ _ (hcases _ A.property) (hcases _ B.property) (fun h => hne (Subtype.ext h)) hmeet⟩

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
      ∃ R, R ⊆ cross S' ∧ Fits (cross S' \ R) 4 ∧
        ∃ c : ↑(base ∪ S' ∪ crossPairs R) → Fin 8, Proper c) :
    ∃ R, R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
  let S' := S.image (map e.toEmbedding)
  obtain ⟨R',hsub,hfit,c,hc⟩ := h
  let F := Equiv.prodCongr e e
  let R := (cross S).filter fun p => F p ∈ R'
  have hmove (p : Fin 12 × Fin 12) (hp : p ∈ cross S \ R) : F p ∈ cross S' \ R' := by
    obtain ⟨hpc,hpr⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(cross_transport he S p).mpr hpc,
      fun hh => hpr (mem_filter.mpr ⟨hpc,hh⟩)⟩
  have hbound (f : Fin 12 × Fin 12 → Fin 12) (hf : ∀ p, f (F p) = e (f p))
      (h : ∀ x, ((cross S' \ R').filter (fun p => f p = x)).card ≤ 4) (x : Fin 12) :
      ((cross S \ R).filter (fun p => f p = x)).card ≤ 4 := by
    let G := (cross S \ R).filter (fun p => f p = x)
    have hsub' : G.image F ⊆ (cross S' \ R').filter (fun p => f p = e x) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hmove p hp', (hf p).trans (congrArg e heq)⟩
    change G.card ≤ 4
    rw [← card_image_of_injective _ F.injective]
    exact (card_le_card hsub').trans (h _)
  refine ⟨R,filter_subset _ _,⟨hbound Prod.fst (fun _ => rfl) hfit.1,
    hbound Prod.snd (fun _ => rfl) hfit.2⟩,?_⟩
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
[
  [],
  [224, 800, 1344, 3712],
  [224, 800, 3392],
  [480, 3616],
  [224, 1824],
  [224, 3840],
  [480],
  [224, 800, 1344, 1664, 2432, 2624, 3104],
  [224, 800, 1344, 2432, 2624, 3104],
  [224, 800, 1344, 2624, 3104],
  [224, 800, 1344, 2688, 3104],
  [224, 800, 1344, 3104],
  [224, 800, 1344, 1664],
  [224, 800, 1344, 2688],
  [224, 800, 3104],
  [224, 800, 1344],
  [224, 800, 3136],
  [224, 800],
  [224, 1792],
  [224]
]

private def largeCandidates : List Nat :=
  ((List.range 128).map (· * 32)).filter (fun m => 3 ≤ count12 m && count12 m ≤ 4)

private def transitions : List (List (Nat × Nat × Nat)) :=
[
  [(224, 19, 151368982868496), (352, 19, 151344823677456), (416, 19, 151343565386256), (448, 19, 151343502471696),
   (480, 6, 170103916474896), (608, 19, 151022701130256), (672, 19, 151021442839056), (704, 19, 151021379924496),
   (736, 6, 169717369418256), (800, 19, 151005336711696), (832, 19, 151005273797136), (864, 6, 169697236759056),
   (896, 19, 151004518822416), (928, 6, 169696230126096), (960, 6, 169696182940176), (1120, 19, 146899532526096),
   (1184, 19, 146898274234896), (1216, 19, 146898211320336), (1248, 6, 164563408663056), (1312, 19, 146882168107536),
   (1344, 19, 146882105192976), (1376, 6, 164543276003856), (1408, 19, 146881350218256), (1440, 6, 164542269370896),
   (1472, 6, 164542222184976), (1568, 19, 146688894579216), (1600, 19, 146688831664656), (1632, 6, 164285577966096),
   (1664, 19, 146688076689936), (1696, 6, 164284571333136), (1728, 6, 164284524147216), (1792, 19, 146680023626256),
   (1824, 6, 164272491737616), (1856, 6, 164272444551696), (1920, 6, 164271941235216), (2144, 19, 97421509276176),
   (2208, 19, 97420250984976), (2240, 19, 97420188070416), (2272, 6, 98592710996496), (2336, 19, 97404144857616),
   (2368, 19, 97404081943056), (2400, 6, 98572578337296), (2432, 19, 97403326968336), (2464, 6, 98571571704336),
   (2496, 6, 98571524518416), (2592, 19, 97210871329296), (2624, 19, 97210808414736), (2656, 6, 98314880299536),
   (2688, 19, 97210053440016), (2720, 6, 98313873666576), (2752, 6, 98313826480656), (2816, 19, 97202000376336),
   (2848, 6, 98301794071056), (2880, 6, 98301746885136), (2944, 6, 98301243568656), (3104, 19, 95149287027216),
   (3136, 19, 95149224112656), (3168, 6, 95222503846416), (3200, 19, 95148469137936), (3232, 6, 95221497213456),
   (3264, 6, 95221450027536), (3328, 19, 95140416074256), (3360, 6, 95209417617936), (3392, 6, 95209370432016),
   (3456, 6, 95208867115536), (3584, 19, 95075991564816), (3616, 6, 95080568599056), (3648, 6, 95080521413136),
   (3712, 6, 95080018096656), (3840, 6, 95075991564816)],
  [],
  [(1664, 1, 201594667020816), (2688, 1, 135623969354256)],
  [],
  [(2368, 2, 134924611105296), (2432, 2, 134923604472336), (2624, 2, 134602488558096), (2688, 2, 134601481925136),
   (3136, 2, 130479319953936), (3200, 2, 130478313320976)],
  [],
  [(1568, 4, 200629101539856), (1600, 4, 200629022896656), (1664, 4, 200628016263696), (1792, 4, 200615936668176),
   (2592, 4, 118165729456656), (2624, 4, 118165650813456), (2688, 4, 118164644180496), (2816, 4, 118152564584976),
   (3104, 4, 114042560852496), (3136, 4, 114042482209296), (3200, 4, 114041475576336), (3328, 4, 114029395980816),
   (3584, 5, 95075991564816), (3616, 3, 113840982602256), (3648, 3, 113840888230416), (3712, 3, 113839629939216),
   (3840, 3, 113823523811856)],
  [],
  [(1664, 7, 95157843407376)],
  [(1664, 8, 181872415224336), (2432, 8, 99602316669456)],
  [],
  [(1664, 9, 129238172971536), (2432, 9, 152237722841616), (2624, 9, 152400294064656), (2688, 10, 113840982602256)],
  [(2432, 9, 132651838353936), (2624, 9, 132330470781456), (3104, 9, 129238172971536)],
  [(3104, 10, 113840982602256)],
  [(1344, 11, 130398333186576), (1408, 11, 130398081528336), (1600, 11, 130333908677136), (1664, 11, 130333657018896),
   (2368, 11, 113905658769936), (2432, 11, 113905407111696), (2624, 11, 113841234260496), (2688, 11, 113840982602256)],
  [(1664, 12, 199460322030096), (2432, 11, 133820051632656), (2624, 11, 133490630996496), (2688, 13, 188461173977616),
   (3104, 11, 130398333186576), (3200, 13, 183307150307856), (3584, 13, 183093240803856), (3712, 1, 201853371691536)],
  [(1408, 13, 183306395333136), (1664, 13, 183048697295376), (2432, 13, 117335697666576), (2688, 13, 117077999628816)],
  [(1344, 15, 201853371691536), (1408, 15, 201852365058576), (1600, 15, 201595673653776), (1664, 15, 201594667020816),
   (2368, 15, 135882674024976), (2432, 15, 135881667392016), (2624, 15, 135624975987216), (2688, 15, 135623969354256),
   (3104, 14, 113840982602256), (3136, 16, 151369501913616), (3200, 16, 151368998597136), (3328, 16, 151138479649296),
   (3392, 2, 188525850145296), (3456, 2, 188525598487056), (3584, 16, 151009630630416), (3648, 2, 188461425635856),
   (3712, 2, 188461173977616)],
  [(2336, 16, 132584220930576), (2368, 16, 132584142287376), (2432, 16, 132583135654416), (2592, 16, 132326522892816),
   (2624, 16, 132326444249616), (2688, 16, 132325437616656), (3104, 16, 129234146439696), (3136, 16, 129234067796496),
   (3200, 16, 129233061163536)],
  [(800, 17, 188461173977616), (832, 17, 188461111063056), (896, 17, 188460356088336), (1312, 17, 183307213222416),
   (1344, 17, 183307150307856), (1408, 17, 183306395333136), (1568, 17, 183049515184656), (1600, 17, 183049452270096),
   (1664, 17, 183048697295376), (1792, 18, 199456295498256), (1824, 4, 202973298045456), (1856, 4, 202973266588176),
   (1920, 4, 202973014929936), (2336, 17, 117336515555856), (2368, 17, 117336452641296), (2432, 17, 117335697666576),
   (2592, 17, 117078817518096), (2624, 17, 117078754603536), (2688, 17, 117077999628816), (2816, 18, 100500248998416),
   (2848, 4, 153495274795536), (2880, 4, 153495243338256), (2944, 4, 153494991680016), (3104, 17, 113986441064976),
   (3136, 17, 113986378150416), (3200, 17, 113985623175696), (3328, 18, 95346288243216), (3360, 4, 151433690493456),
   (3392, 4, 151433659036176), (3456, 4, 151433407377936), (3584, 18, 95088590205456), (3616, 4, 151369265984016),
   (3648, 4, 151369234526736), (3712, 4, 151368982868496), (3840, 5, 151368982868496)]
]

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
    (h3 : 3 ≤ A.card) (h4 : A.card ≤ 4) : encode12 A ∈ largeCandidates := by
  have c : (List.range 4096).all (fun m =>
      !(m &&& 4064 == m && 3 ≤ count12 m && count12 m ≤ 4) ||
        largeCandidates.contains m) = true := by decide +kernel
  have hmask : encode12 A &&& 4064 = encode12 A := by
    rw [← outer_mask, ← encode12_inter, inter_eq_left.mpr hsub]
  have h := List.all_eq_true.mp c (encode12 A) (List.mem_range.mpr (encode12_lt A))
  simpa [hmask, count12_encode12, h3, h4, List.contains_iff_mem] using h

private theorem checked_step {i : Nat} (hi : i < profiles.length) (A : Block)
    (hA : A ⊆ outer) (h3 : 3 ≤ A.card) (h4 : A.card ≤ 4)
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
    refine List.mem_filter.mpr ⟨largeCandidate hA h3 h4, List.all_eq_true.mpr ?_⟩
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
    (hshape : ∀ A ∈ J, A ⊆ outer ∧ 3 ≤ A.card ∧ A.card ≤ 4)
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
    obtain ⟨hAo, h3, h4⟩ := hshape A (mem_insert_self _ _)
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
      (by simpa [B] using h3) (by simpa [B] using h4) hfit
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

/-- Labels zero through three attach that frame point. Label four leaves
the outer line unchanged. -/
private def attachFrame (m : Nat) (label : Fin 5) : Nat :=
  if label.val < 4 then m ||| (2 ^ label.val) else m

private def innerLines (i : Nat) (label : Nat → Fin 5) : List Nat :=
  (outerLines i).map (fun m => attachFrame m (label m))

private def SpaceValid (blocks : List Nat) : Prop :=
  let S := stateOf12 blocks
  (∀ A ∈ S, A.card ≤ 4) ∧
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) ∧
  (4 ≤ (S.filter fun A => 3 ≤ A.card).card) ∧
  ((S.filter fun A => 3 ≤ A.card).card ≤ 12) ∧
  (∀ x ∈ outer, ∃ A ∈ S, 3 ≤ A.card ∧ x ∈ A) ∧
  (∑ A ∈ S, (A.card.choose 2 - 1)) ≤ 25

/-- Check the line size, linearity, support, and cost on the finite mask set. -/
private def Valid (blocks : List Nat) : Prop :=
  let M := blocks.toFinset
  let big := M.filter (fun m => 3 ≤ count12 m)
  (∀ a ∈ M, count12 a ≤ 4) ∧
  (∀ a ∈ M, ∀ b ∈ M, a ≠ b → count12 (a &&& b) ≤ 1) ∧
  (4 ≤ big.card) ∧ (big.card ≤ 12) ∧
  (∀ j ∈ (List.range' 5 7).toFinset, ∃ m ∈ big, m.testBit j = true) ∧
  (∑ m ∈ M, ((count12 m).choose 2 - 1)) ≤ 25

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
  obtain ⟨hs,hl,hn,hx,hcov,hcost⟩ := h
  refine ⟨?_,?_,by rwa [hbigcard],by rwa [hbigcard],?_,?_⟩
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
  · change (∑ m ∈ M, ((count12 m).choose 2 - 1)) ≤ 25
    change (∑ a ∈ M.image decode12, (a.card.choose 2 - 1)) ≤ 25 at hcost
    rw [sum_image (fun _ ha _ hb => hinj ha hb)] at hcost
    calc
      (∑ m ∈ M, ((count12 m).choose 2 - 1)) =
          (∑ m ∈ M, ((decode12 m).card.choose 2 - 1)) :=
        sum_congr rfl (fun m hm => by rw [hcard m hm])
      _ ≤ 25 := hcost

/-- An eight-color certificate for each valid assignment in the indicated
range of profiles. A certificate is a list of eight lists of block masks. -/
private def ColorRange (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i ≤ hi →
  ∀ label : Nat → Fin 5, Valid (innerLines i label) →
    ∃ colors : List (List Nat), checkColors (innerLines i label) colors = true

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
    ∃ a : Fin 5, attachFrame (encode12 (A ∩ outer)) a = encode12 A := by
  rcases Nat.eq_zero_or_pos (A ∩ frame).card with h0 | h1
  · have he := inner_partition A hc
    rw [card_eq_zero.mp h0, empty_union] at he
    exact ⟨4, by rw [he]; rfl⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show (A ∩ frame).card = 1 by omega)
    have hxf := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hx4 : x.val < 4 := by simpa [frame] using hxf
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
    ∃ label : Nat → Fin 5, stateOf12 (innerLines i label) = S ∧
      ∀ m ∈ innerLines i label, m < 4096 := by
  classical
  have ho := outer_complete hi hp (fun A ha => (hsize A ha).2.1) hlin hcov
  have hex (m : Nat) (hm : m ∈ outerLines i) :
      ∃ l : Fin 5, ∃ A ∈ S, encode12 (A ∩ outer) = m ∧ attachFrame m l = encode12 A := by
    obtain ⟨A,ha,rfl⟩ := (ho m).mp hm
    obtain ⟨l,hl⟩ := label_exists A (hsize A ha).1 (hsize A ha).2.2
    exact ⟨l,A,ha,rfl,hl⟩
  let label (m : Nat) : Fin 5 := if hm : m ∈ outerLines i then (hex m hm).choose else 4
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

/-- Outer profiles containing a line of size four. -/
def H1 : Prop := ColorRange 1 6
/-- At least three outer triples. -/
def H2 : Prop := ColorRange 7 16
/-- Exactly two outer triples. -/
def H3 : Prop := ColorRange 17 18
/-- One outer triple. -/
def H4 : Prop := ColorRange 19 19

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4 S hlarge hsize hlin hcov hmin hmax hsup hcost
  change (∃ A ∈ S, 3 ≤ (A ∩ outer).card) at hlarge
  change (∀ A ∈ S, cone ∉ A ∧ 2 ≤ (A ∩ outer).card ∧
    (A ∩ frame).card ≤ 1 ∧ A.card ≤ 4) at hsize
  change (∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∈ A) at hcov
  change (∀ x ∈ outer, ∃ A ∈ S, 3 ≤ A.card ∧ x ∈ A) at hsup
  let J := (S.image (fun A => A ∩ outer)).filter (fun A => 3 ≤ A.card)
  have hJ : J.Nonempty := by
    obtain ⟨A,ha,hA⟩ := hlarge
    exact ⟨A ∩ outer, mem_filter.mpr ⟨mem_image_of_mem _ ha,hA⟩⟩
  have hJshape : ∀ A ∈ J, A ⊆ outer ∧ 3 ≤ A.card ∧ A.card ≤ 4 := by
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
  have hi19 : i ≤ 19 := by
    have hn : profiles.length = 20 := rfl
    omega
  apply pullback he S
  let S' := S.image (map e.toEmbedding)
  have hs (A : Block) (ha : A ∈ S') :
      cone ∉ A ∧ 2 ≤ (A ∩ outer).card ∧ (A ∩ frame).card ≤ 1 ∧ A.card ≤ 4 := by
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
      (∀ A ∈ T, A.card ≤ 4) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (4 ≤ (T.filter fun A => 3 ≤ A.card).card) ∧
      ((T.filter fun A => 3 ≤ A.card).card ≤ 12) ∧
      (∀ x ∈ outer, ∃ A ∈ T, 3 ≤ A.card ∧ x ∈ A) ∧
      (∑ A ∈ T, (A.card.choose 2 - 1)) ≤ 25
    dsimp only
    rw [hlabel]
    refine ⟨fun A ha => (hs A ha).2.2.2,hl,by rwa [hcount],by rwa [hcount],?_,?_⟩
    · intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      obtain ⟨A,ha,hAc,hy⟩ := hsup y ((respects_outer he y).mp hx)
      exact ⟨A.map e.toEmbedding,mem_image_of_mem _ ha,by simpa using hAc,
        mem_map_equiv.mpr hy⟩
    · change (∑ A ∈ S.image (map e.toEmbedding), (A.card.choose 2 - 1)) ≤ 25
      rw [sum_image (fun _ _ _ _ h => map_injective _ h)]
      simpa using hcost
  have hv := valid_masks hbound hvalid
  have hcert : ∃ colors, checkColors (innerLines i label) colors = true := by
    by_cases ha : i ≤ 6
    · exact h1 i hi0 ha label hv
    by_cases hb : i ≤ 16
    · exact h2 i (by omega) hb label hv
    by_cases hc : i ≤ 18
    · exact h3 i (by omega) hc label hv
    exact h4 i (by omega) hi19 label hv
  obtain ⟨colors,hcolors⟩ := hcert
  have hr := color_result (innerLines i label) colors hbound hcolors
  rwa [hlabel] at hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
