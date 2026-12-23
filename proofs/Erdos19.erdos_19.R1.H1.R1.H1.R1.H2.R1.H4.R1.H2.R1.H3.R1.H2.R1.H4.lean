import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-! Eight-color certificates for one outer triple. -/

namespace E19OneTriple
open Finset
open scoped Classical


private abbrev Point := Fin 12

private abbrev Block := Finset Point

private abbrev Blocks := Finset Block

private def frame : Block := univ.filter (fun v => v.val < 4)

private def outer : Block := univ.filter (fun v => 5 ≤ v.val)

private def cone : Point := 4

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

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

private def pairMasks (is js : List Nat) : List Nat :=
  is.flatMap fun i => (js.filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def outerPairs : List Nat := pairMasks (List.range' 5 7) (List.range' 5 7)

private def crossMasks : List Nat := pairMasks (List.range 5) (List.range' 5 7)

private def freePair (blocks : List Nat) (p : Nat) : Bool :=
  blocks.all (fun b => (b &&& p) != p)

private def pairwiseDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, acc => (m &&& acc) == 0 && pairwiseDisjoint ms (m ||| acc)

private structure Row where
  blocks : List Nat
  colors : List (List Nat)

private def missing (r : Row) : List Nat :=
  crossMasks.filter (fun p => freePair r.blocks p && !r.colors.flatten.contains p)

private def checkColors (blocks : List Nat) (colors : List (List Nat)) : Bool :=
  (colors.length == 8) &&
  colors.all (fun ms => pairwiseDisjoint ms 0) &&
  ([15, 17, 18, 20, 24] ++ blocks).all colors.flatten.contains &&
  (List.range 12).all (fun i => ((missing ⟨blocks, colors⟩).filter (fun m => m.testBit i)).length ≤ 4)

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

private def outerLines (i : Nat) : List Nat :=
  let large := profiles[i]?.getD []
  large ++ outerPairs.filter (freePair large)

private def attachFrame (m : Nat) (label : Fin 5) : Nat :=
  if label.val < 4 then m ||| (2 ^ label.val) else m

private def innerLines (i : Nat) (label : Nat → Fin 5) : List Nat :=
  (outerLines i).map (fun m => attachFrame m (label m))

private def Valid (blocks : List Nat) : Prop :=
  let M := blocks.toFinset
  let big := M.filter (fun m => 3 ≤ count12 m)
  (∀ a ∈ M, count12 a ≤ 4) ∧
  (∀ a ∈ M, ∀ b ∈ M, a ≠ b → count12 (a &&& b) ≤ 1) ∧
  (4 ≤ big.card) ∧ (big.card ≤ 12) ∧
  (∀ j ∈ (List.range' 5 7).toFinset, ∃ m ∈ big, m.testBit j = true) ∧
  (∑ m ∈ M, ((count12 m).choose 2 - 1)) ≤ 25

private def ColorRange (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i ≤ hi →
  ∀ label : Nat → Fin 5, Valid (innerLines i label) →
    ∃ colors : List (List Nat), checkColors (innerLines i label) colors = true

private def baseMasks : List Nat := [15, 17, 18, 20, 24]

private def reserved (extra : List Nat) (bs : List Nat) (i : Nat) : List Nat :=
  crossMasks.filter fun p => p.testBit i && (freePair bs p && !extra.contains p)

private theorem reserved_mono {as bs xs ys : List Nat} {i : Nat}
    (hab : as ⊆ bs) (hxy : xs ⊆ ys) :
    (reserved ys bs i).length ≤ (reserved xs as i).length := by
  unfold reserved
  apply List.Sublist.length_le
  generalize crossMasks = qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    let good (xs as : List Nat) := q.testBit i && (freePair as q && !xs.contains q)
    change ((q :: qs).filter _).Sublist ((q :: qs).filter _)
    have impl (h : good ys bs = true) : good xs as = true := by
      simp only [good, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      have hnot : xs.contains q = false := Bool.eq_false_iff.mpr (fun hm =>
        (Bool.eq_false_iff.mp h.2.2) (List.contains_iff_mem.mpr (hxy (List.contains_iff_mem.mp hm))))
      exact ⟨h.1, List.all_eq_true.mpr fun m hm =>
        List.all_eq_true.mp h.2.1 _ (hab hm), hnot⟩
    simp only [List.filter_cons]
    by_cases hp : good ys bs = true
    · rw [if_pos hp, if_pos (impl hp)]
      exact ih.cons_cons q
    · rw [if_neg hp]
      by_cases hn : good xs as = true
      · rw [if_pos hn]
        exact ih.cons q
      · rw [if_neg hn]
        exact ih

private theorem shrink_and {a b c d : Nat} (hab : a &&& b = a)
    (hcd : c &&& d = c) (hbd : b &&& d = 0) : a &&& c = 0 := by
  calc
    a &&& c = (a &&& b) &&& (c &&& d) := by rw [hab, hcd]
    _ = (a &&& c) &&& (b &&& d) := by ac_rfl
    _ = 0 := by simp [hbd]

private theorem shrink_color {f : Nat → Nat} {ms : List Nat} {x y : Nat}
    (hf : ∀ m ∈ ms, f m &&& m = f m) (hy : y &&& x = y)
    (hs : pairwiseDisjoint ms x = true) : pairwiseDisjoint (ms.map f) y = true := by
  induction ms generalizing x y with
  | nil => rfl
  | cons a as ih =>
    simp only [pairwiseDisjoint, List.map_cons, Bool.and_eq_true, beq_iff_eq] at hs ⊢
    have ha := hf a (by simp)
    refine ⟨shrink_and ha hy hs.1, ih (fun m hm => hf m (by simp [hm])) ?_ hs.2⟩
    rw [Nat.and_or_distrib_left]
    rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, ha, hy]
    apply Nat.eq_of_testBit_eq
    intro i
    have haf := congrArg (fun m : Nat => m.testBit i) ha
    have hyx := congrArg (fun m : Nat => m.testBit i) hy
    simp only [Nat.testBit_or, Nat.testBit_and] at haf hyx ⊢
    revert haf hyx
    cases (f a).testBit i <;> cases a.testBit i <;> cases y.testBit i <;> cases x.testBit i <;> decide

private theorem flatten_map_inner (f : Nat → Nat) (cs : List (List Nat)) :
    (cs.map (List.map f)).flatten = cs.flatten.map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

private theorem color_transfer {new extra : List Nat} {colors : List (List Nat)}
    (f : Nat → Nat) (hshrink : ∀ m ∈ colors.flatten, f m &&& m = f m)
    (hlen : colors.length = 8)
    (hdisj : ∀ c ∈ colors, pairwiseDisjoint c 0 = true)
    (hcover : baseMasks ++ new ⊆ colors.flatten.map f)
    (hextra : extra ⊆ colors.flatten.map f)
    (hreserve : ∀ i ∈ List.range 12, ∃ witness : List Nat,
      witness ⊆ new ∧ (reserved extra witness i).length ≤ 4) :
    checkColors new (colors.map (List.map f)) = true := by
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  refine ⟨⟨⟨hlen, ?_⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact shrink_color (fun m hm => hshrink m (List.mem_flatten.mpr ⟨d,hd,hm⟩))
      (by simp) (hdisj d hd)
  · intro m hm
    simpa only [flatten_map_inner] using hcover hm
  · intro i hi
    obtain ⟨w,hw,hr⟩ := hreserve i hi
    have h := reserved_mono (i := i) hw hextra
    rw [← flatten_map_inner] at h
    simpa only [reserved, missing, List.filter_filter] using h.trans hr

/-- Relabel a bounded incidence mask by a permutation of the twelve points. -/
private def move (e : Equiv.Perm Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem move_bit (e : Equiv.Perm Point) (m j : Nat) :
    (move e m).testBit j = if hj : j < 12 then m.testBit (e.symm ⟨j,hj⟩).val else false := by
  apply Bool.eq_iff_iff.mpr
  rw [move, testBit_encode12_nat]
  by_cases hj : j < 12
  · simp only [dif_pos hj]
    constructor
    · rintro ⟨i, hi, hij⟩
      have eq : i = ⟨j,hj⟩ := Fin.ext hij
      subst i
      obtain ⟨x,hx,he⟩ := mem_map.mp hi
      have hex : x = e.symm ⟨j,hj⟩ := e.injective (by simpa using he)
      have hmem : e.symm ⟨j,hj⟩ ∈ decode12 m := hex ▸ hx
      exact (mem_filter.mp hmem).2
    · intro hm
      refine ⟨⟨j,hj⟩,mem_map.mpr ⟨e.symm ⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hm⟩,?_⟩,rfl⟩
      exact e.apply_symm_apply _
  · simp only [dif_neg hj, Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, rfl⟩
    exact hj i.isLt

private theorem move_zero (e : Equiv.Perm Point) : move e 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [move_bit]
  split <;> simp

private theorem move_and (e : Equiv.Perm Point) (a b : Nat) :
    move e (a &&& b) = move e a &&& move e b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,move_bit]
  split <;> rfl

private theorem move_or (e : Equiv.Perm Point) (a b : Nat) :
    move e (a ||| b) = move e a ||| move e b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or,move_bit]
  split <;> rfl

private theorem move_inj {e : Equiv.Perm Point} {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h : move e a = move e b) : a = b := by
  have eq := map_injective e.toEmbedding (encode12_injective h)
  rw [← encode12_decode12 ha, ← encode12_decode12 hb, eq]

private theorem move_comp {e g : Equiv.Perm Point} (m : Nat) :
    move g (move e m) = move (e.trans g) m := by
  simp [move, decode12_encode12, Finset.map_map]

private theorem move_symm {e : Equiv.Perm Point} {m : Nat} (h : m < 4096) :
    move e.symm (move e m) = m := by
  rw [move_comp, Equiv.self_trans_symm]
  simpa [move] using encode12_decode12 h

private theorem perm_move_not_free {e : Equiv.Perm Point} {m p : Nat} (hp : p < 4096) :
    (move e m &&& move e p == move e p) = (m &&& p == p) := by
  apply Bool.eq_iff_iff.mpr
  rw [← move_and,beq_iff_eq,beq_iff_eq]
  exact ⟨move_inj (Nat.and_le_right.trans_lt hp) hp,congrArg _⟩

private theorem perm_move_free {e : Equiv.Perm Point} {bs : List Nat} {p : Nat} (hp : p < 4096) :
    freePair (bs.map (move e)) (move e p) = freePair bs p := by
  induction bs with
  | nil => rfl
  | cons m ms ih =>
    change ((move e m &&& move e p != move e p) && freePair (ms.map (move e)) (move e p)) = _
    change _ = ((m &&& p != p) && freePair ms p)
    rw [ih]
    simp only [bne, perm_move_not_free hp]

private theorem perm_move_disjoint (e : Equiv.Perm Point) (bs : List Nat) (a : Nat)
    (h : pairwiseDisjoint bs a = true) : pairwiseDisjoint (bs.map (move e)) (move e a) = true := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq, List.map_cons] at h ⊢
    exact ⟨by rw [← move_and,h.1,move_zero],by rw [← move_or]; exact ih _ h.2⟩

private theorem move_mem {e : Equiv.Perm Point} {m : Nat} {bs : List Nat} (hm : m < 4096)
    (hb : ∀ b ∈ bs, b < 4096) : (bs.map (move e)).contains (move e m) = bs.contains m := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  exact ⟨fun ⟨b,hb',h⟩ => move_inj (hb b hb') hm h ▸ hb', fun h => ⟨m,h,rfl⟩⟩

private theorem cross_lt (p : Nat) (hp : p ∈ crossMasks) : p < 4096 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : crossMasks.all (fun q => decide (q < 4096)) = true) p hp)

private theorem move_reserved {e : Equiv.Perm Point} {cs bs : List Nat} {i : Point}
    (hp : (crossMasks.map (move e)).Perm crossMasks) (hc : ∀ c ∈ cs, c < 4096) :
    (reserved (cs.map (move e)) (bs.map (move e)) (e i).val).length =
      (reserved cs bs i.val).length := by
  unfold reserved
  rw [← (hp.filter _).length_eq,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro p hmem
  have bit : (move e p).testBit (e i).val = p.testBit i.val := by simp [move_bit,(e i).isLt]
  simp only [Function.comp_apply,perm_move_free (cross_lt p hmem),move_mem (cross_lt p hmem) hc,bit]

private theorem move_certificate {e : Equiv.Perm Point} {bs : List Nat} {cs : List (List Nat)}
    (hp : (crossMasks.map (move e)).Perm crossMasks)
    (hb : (baseMasks.map (move e)).Perm baseMasks)
    (hc : ∀ c ∈ cs.flatten, c < 4096)
    (h : checkColors bs cs = true) :
    checkColors (bs.map (move e)) (cs.map (List.map (move e))) = true := by
  simp only [checkColors,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,List.length_map,flatten_map_inner] at h ⊢
  obtain ⟨⟨⟨hlen,hdisj⟩,hcover⟩,hrem⟩ := h
  refine ⟨⟨⟨hlen,?_⟩,?_⟩,?_⟩
  · intro c hc'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc'
    simpa only [move_zero] using perm_move_disjoint e d 0 (hdisj d hd)
  · intro m hm
    change m ∈ baseMasks ++ bs.map (move e) at hm
    have hm' := (hb.append_right (bs.map (move e))).symm.subset hm
    rw [← List.map_append] at hm'
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm'
    exact List.mem_map.mpr ⟨n,hcover n hn,rfl⟩
  · intro i hi
    let j : Point := e.symm ⟨i,List.mem_range.mp hi⟩
    have hj : (e j).val = i := by simp [j]
    have hr := move_reserved (i := j) (bs := bs) hp hc
    rw [hj] at hr
    have hrem' := hrem j.val (List.mem_range.mpr j.isLt)
    have he : (reserved cs.flatten bs j.val).length ≤ 4 := by
      simpa only [reserved,missing,List.filter_filter] using hrem'
    simpa only [reserved,missing,List.filter_filter,flatten_map_inner] using hr.trans_le he


/-- A certificate records a coloring of the saturated lines and the added cross pairs. -/
private structure Template where
  attached : Bool
  frames : List Nat
  blocks : List Nat
  extras : List Nat
  colors : List (List Nat)

private def hasFrame (m : Nat) : Bool := m &&& 15 != 0

private def needsBlock (r : Template) (i : Nat) : Bool :=
  if i < 4 then r.blocks.any (fun m => m.testBit i)
  else (8 ≤ i || (r.attached && 5 ≤ i))

private def projection (m : Nat) : Nat := m &&& 4064

private def tripleAt (r : Template) (i : Nat) : Bool :=
  i < 4 && r.blocks.any (fun m => (projection m == 224) && m.testBit i)

private def eligible (r : Template) (i m : Nat) : Bool :=
  hasFrame m && m.testBit i && (!tripleAt r i || projection m == 224)

private def checkTemplate (r : Template) : Bool :=
  (r.colors.length == 8) &&
  r.colors.all (fun c => pairwiseDisjoint c 0) &&
  (baseMasks ++ r.blocks ++ r.extras).all r.colors.flatten.contains &&
  r.colors.flatten.all (fun m => m < 4096) &&
  (baseMasks ++ r.extras).all (fun m => !r.blocks.contains m) &&
  (List.range 12).all (fun i =>
    ((reserved r.extras [] i).length ≤ 4) ||
    (needsBlock r i && r.blocks.all (fun m =>
      !eligible r i m || (reserved r.extras [m] i).length ≤ 4)))


private def crossAt (i : Nat) : List Nat :=
  if i < 5 then pairMasks [i] (List.range' 5 7) else pairMasks (List.range 5) [i]

private theorem crossAt_eq {i : Nat} (hi : i ∈ List.range 12) :
    crossAt i = crossMasks.filter (fun p => p.testBit i) := by
  have h : (List.range 12).all (fun i =>
    crossAt i == crossMasks.filter (fun p => p.testBit i)) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h i hi)

private def reservedAt (extra bs : List Nat) (i : Nat) : List Nat :=
  (crossAt i).filter fun p => freePair bs p && !extra.contains p

private theorem reservedAt_eq (extra bs : List Nat) {i : Nat} (hi : i ∈ List.range 12) :
    reservedAt extra bs i = reserved extra bs i := by
  rw [reservedAt,crossAt_eq hi,List.filter_filter,reserved]
  congr 1
  funext p
  rw [Bool.and_comm]

private def fastTemplate (r : Template) : Bool :=
  (r.colors.length == 8) &&
  r.colors.all (fun c => pairwiseDisjoint c 0) &&
  (baseMasks ++ r.blocks ++ r.extras).all r.colors.flatten.contains &&
  r.colors.flatten.all (fun m => m < 4096) &&
  (baseMasks ++ r.extras).all (fun m => !r.blocks.contains m) &&
  (List.range 12).all (fun i =>
    ((reservedAt r.extras [] i).length ≤ 4) ||
    (needsBlock r i && r.blocks.all (fun m =>
      !eligible r i m || (reservedAt r.extras [m] i).length ≤ 4)))


private theorem fastTemplate_sound {r : Template} (ht : fastTemplate r = true) :
    checkTemplate r = true := by
  simp only [checkTemplate,fastTemplate,Bool.and_eq_true] at ht ⊢
  refine ⟨ht.1,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  simpa only [reservedAt_eq _ _ hi] using List.all_eq_true.mp ht.2 i hi


private def shrinkTo (old target : List Nat) (a : Nat) : Nat :=
  if old.contains a then (target.find? (fun b => projection a == projection b)).getD a else a

private theorem shrink_find {old target : List Nat} {a b : Nat}
    (ht : ∀ x ∈ target, ∀ y ∈ target, projection x = projection y → x = y)
    (ha : a ∈ old) (hb : b ∈ target) (hp : projection a = projection b) :
    shrinkTo old target a = b := by
  unfold shrinkTo
  rw [if_pos (List.contains_iff_mem.mpr ha)]
  have hsome : ∃ c, target.find? (fun c => projection a == projection c) = some c := by
    have hh : (target.find? (fun c => projection a == projection c)).isSome = true :=
      List.find?_isSome.mpr ⟨b,hb,show (projection a == projection b) = true from beq_iff_eq.mpr hp⟩
    cases h : target.find? (fun c => projection a == projection c) with
    | none => simp [h] at hh
    | some c => exact ⟨c,rfl⟩
  obtain ⟨c,hc⟩ := hsome
  have hcm : c ∈ target := List.mem_of_find?_eq_some hc
  have hcp : projection a = projection c := beq_iff_eq.mp (List.find?_some (p := fun c => projection a == projection c) hc)
  simp only [hc,Option.getD_some]
  exact ht _ hcm _ hb (hcp.symm.trans hp)

private theorem template_sound {r : Template} {target : List Nat}
    (ht : checkTemplate r = true)
    (huniq : ∀ x ∈ target, ∀ y ∈ target, projection x = projection y → x = y)
    (hsub : ∀ a ∈ r.blocks, ∃ b ∈ target, projection a = projection b ∧ b &&& a = b)
    (hproj : ∀ b ∈ target, ∃ a ∈ r.blocks, projection a = projection b)
    (heligible : ∀ i ∈ List.range 12, needsBlock r i = true →
      ∃ m ∈ r.blocks, m ∈ target ∧ eligible r i m = true) :
    ∃ cs, checkColors target cs = true ∧ ∀ c ∈ cs.flatten, c < 4096 := by
  simp only [checkTemplate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,Bool.not_eq_true',Bool.or_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hlen,hdisj⟩,hcover⟩,hlt⟩,hkeep⟩,hrem⟩ := ht
  let f := shrinkTo r.blocks target
  have keep (m : Nat) (hm : m ∈ baseMasks ++ r.extras) : f m = m := by
    exact if_neg (by rw [hkeep m hm]; decide)
  have shr (m : Nat) (hm : m ∈ r.colors.flatten) : f m &&& m = f m := by
    by_cases h : m ∈ r.blocks
    · obtain ⟨b,hb,hpb,hs⟩ := hsub m h
      change shrinkTo _ _ _ &&& _ = shrinkTo _ _ _
      rw [shrink_find huniq h hb hpb]
      exact hs
    · have eq : f m = m := if_neg (fun he => h (List.contains_iff_mem.mp he))
      rw [eq,Nat.and_self]
  refine ⟨r.colors.map (List.map f),color_transfer (extra := r.extras) f shr hlen hdisj ?_ ?_ ?_,?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_map.mpr ⟨m,hcover _ (by simp [h]),keep _ (List.mem_append_left _ h)⟩
    · obtain ⟨a,ha,hp⟩ := hproj m h
      exact List.mem_map.mpr ⟨a,hcover _ (by simp [ha]),shrink_find huniq ha h hp⟩
  · intro m hm
    exact List.mem_map.mpr ⟨m,hcover _ (List.mem_append_right _ hm),keep _ (List.mem_append_right _ hm)⟩
  · intro i hi
    rcases hrem i hi with h | ⟨hn,h⟩
    · exact ⟨[],by simp,h⟩
    · obtain ⟨m,hm,hmt,hel⟩ := heligible i hi hn
      refine ⟨[m],by simpa,?_⟩
      rcases h m hm with hbad | hgood
      · simp [hel] at hbad
      · exact hgood
  · rw [flatten_map_inner]
    intro m hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact (by rw [← shr b hb]; exact Nat.and_le_right : f b ≤ b).trans_lt (hlt b hb)


private def projected : List Nat := outerLines 19

private abbrev Line := ↥projected.toFinset
private abbrev Labels := Line → Fin 5

private def soleTriple : Line := ⟨224,by decide +kernel⟩

private def output (a : Labels) : List Nat :=
  projected.attach.map (fun m => attachFrame m.val (a ⟨m.val,List.mem_toFinset.mpr m.property⟩))

private def compatible (a : Labels) : Prop :=
  ∀ m n : Line, m ≠ n → a m = a n → a m ≠ 4 → m.val &&& n.val = 0

private def used (a : Labels) (k : Fin 5) : Prop := ∃ m, a m = k

private def extendsLabel (a b : Labels) : Prop :=
  compatible b ∧
    (∀ m, a m ≠ 4 → b m = a m) ∧ b soleTriple = a soleTriple ∧
    (∀ k, k ≠ 4 → (used a k ↔ used b k))

private def saturated (a : Labels) : Prop :=
  ∀ m, m ≠ soleTriple → a m = 4 →
    ∀ k, k ≠ 4 → used a k → ∃ n : Line, a n = k ∧ m.val &&& n.val ≠ 0

private theorem maximal (a : Labels) (ha : compatible a) :
    ∃ b : Labels, extendsLabel a b ∧ saturated b := by
  classical
  let count (f : Labels) := (Finset.univ.filter (fun m => f m ≠ 4)).card
  let S : Finset Labels := Finset.univ.filter fun f => extendsLabel a f
  have an : a ∈ S := by simp [S,extendsLabel,ha]
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image S count ⟨a,an⟩
  have he := (Finset.mem_filter.mp hb).2
  refine ⟨b,he,?_⟩
  intro m hm hmb k hk hused
  by_contra! hf
  let c : Labels := Function.update b m k
  have hcm : c m = k := Function.update_self m k b
  have hc (n : Line) (hn : n ≠ m) : c n = b n := Function.update_of_ne hn k b
  have hcomp : compatible c := by
    intro u v hne huv hu
    by_cases hum : u = m
    · subst u
      rw [hcm, hc v hne.symm] at huv
      exact hf v huv.symm
    · by_cases hvm : v = m
      · subst v
        rw [hc u hum,hcm] at huv
        rw [Nat.and_comm]
        exact hf u huv
      · rw [hc u hum,hc v hvm] at huv
        rw [hc u hum] at hu
        exact he.1 u v hne huv hu
  have hcExt : extendsLabel a c := by
    refine ⟨hcomp, ?_, (hc soleTriple hm.symm).trans he.2.2.1,?_⟩
    · intro n hn
      have hnm : n ≠ m := fun eg => hn (by subst n; rw [← he.2.1 m hn,hmb])
      exact (hc n hnm).trans (he.2.1 n hn)
    · intro j hj
      rw [he.2.2.2 j hj]
      constructor
      · rintro ⟨n,hn⟩
        have hnm : n ≠ m := fun eg => hj (by subst n; exact hn.symm.trans hmb)
        exact ⟨n,(hc n hnm).trans hn⟩
      · rintro ⟨n,hn⟩
        by_cases hnm : n = m
        · subst n
          rw [hcm] at hn
          rwa [← hn]
        · exact ⟨n,(hc n hnm).symm.trans hn⟩
  have hlt : count b < count c := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      have hnm : n ≠ m := fun h => hn' (h ▸ hmb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hc n hnm]⟩
    · intro eq
      have notb : m ∉ Finset.univ.filter (fun n => b n ≠ 4) := by simp [hmb]
      exact notb (eq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcm]; exact hk⟩))
  exact (not_lt_of_ge (hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcExt⟩))) hlt

private theorem output_mem (a : Labels) (n : Nat) :
    n ∈ output a ↔ ∃ m : Line, attachFrame m.val (a m) = n := by
  simp only [output,List.mem_map]
  constructor
  · rintro ⟨m,_,hm⟩
    exact ⟨⟨m.val,List.mem_toFinset.mpr m.property⟩,hm⟩
  · rintro ⟨⟨m,hm⟩,rfl⟩
    exact ⟨⟨m,List.mem_toFinset.mp hm⟩,List.mem_attach _ _,rfl⟩

private theorem output_label (a : Nat → Fin 5) :
    output (fun m => a m.val) = innerLines 19 a := by
  exact List.attach_map_val (l := projected) (f := fun m => attachFrame m (a m))

private def shape (m : Nat) : Bool :=
  (projection m == m) && ((m == 224) || (count12 m == 2))

private theorem shape_data : projected.all shape = true := by decide +kernel

private theorem mask_shape (m : Line) : projection m.val = m.val ∧
    (m.val = 224 ∨ count12 m.val = 2) := by
  simpa only [shape,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using
    List.all_eq_true.mp shape_data m.val (List.mem_toFinset.mp m.property)

private theorem frameKey (k : Fin 5) :
    (if k.val < 4 then 2 ^ k.val else 0) &&& 4064 = 0 ∧
    (if k.val < 4 then 2 ^ k.val else 0) &&& 15 = (if k.val < 4 then 2 ^ k.val else 0) := by
  fin_cases k <;> decide +kernel

private theorem projection_attach (m : Line) (k : Fin 5) :
    projection (attachFrame m.val k) = m.val := by
  have hm := (mask_shape m).1
  have hk := (frameKey k).1
  by_cases h : k.val < 4
  · rw [if_pos h] at hk
    simpa only [projection,attachFrame,if_pos h,Nat.and_or_distrib_right,hk,Nat.or_zero] using hm
  · simpa only [projection,attachFrame,if_neg h] using hm

private theorem output_unique (a : Labels) :
    ∀ x ∈ output a, ∀ y ∈ output a, projection x = projection y → x = y := by
  intro x hx y hy eq
  obtain ⟨u,rfl⟩ := (output_mem a x).mp hx
  obtain ⟨v,rfl⟩ := (output_mem a y).mp hy
  rw [projection_attach,projection_attach] at eq
  rw [show u = v from Subtype.ext eq]

private theorem output_shrink {a b : Labels} (hab : extendsLabel a b) :
    ∀ x ∈ output b, ∃ y ∈ output a, projection x = projection y ∧ y &&& x = y := by
  intro x hx
  obtain ⟨m,rfl⟩ := (output_mem b x).mp hx
  refine ⟨_,(output_mem a _).mpr ⟨m,rfl⟩,by rw [projection_attach,projection_attach],?_⟩
  by_cases h : a m = 4
  · have eq : attachFrame m.val (a m) = m.val := by simp [h,attachFrame]
    rw [eq]
    unfold attachFrame
    split
    · apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and,Nat.testBit_or]
      cases m.val.testBit i <;> rfl
    · exact Nat.and_self _
  · rw [hab.2.1 m h,Nat.and_self]

private def supports (a : Labels) : Prop :=
  ∀ i ∈ List.range' 8 4, ∃ m : Line, a m ≠ 4 ∧ m.val.testBit i = true

private theorem attached_bit {m : Line} {k : Fin 5} {i : Nat} (hi : 5 ≤ i) :
    (attachFrame m.val k).testBit i = m.val.testBit i := by
  unfold attachFrame
  split <;> rename_i hk
  · rw [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (by omega : k.val ≠ i),Bool.or_false]
  · rfl

private theorem frameBit_of_projection (m : Line) (i : Nat) (hi : i < 4) :
    m.val.testBit i = false := by
  have h := congrArg (fun m : Nat => m.testBit i) (mask_shape m).1
  have hd : (4064 : Nat).testBit i = false := by interval_cases i <;> decide
  simpa only [projection,Nat.testBit_and,hd,Bool.and_false] using h.symm

private theorem attached_frame_bit (m : Line) (k : Fin 5) (i : Nat) (hi : i < 4) :
    (attachFrame m.val k).testBit i = decide (k.val = i) := by
  have hf := frameBit_of_projection m i hi
  unfold attachFrame
  split <;> rename_i h
  · simp [Nat.testBit_or,Nat.testBit_two_pow,hf]
  · rw [hf,decide_eq_false (by omega : k.val ≠ i)]

private theorem hasFrame_attach (m : Line) (k : Fin 5) :
    hasFrame (attachFrame m.val k) = true ↔ k ≠ 4 := by
  have hm : m.val &&& 15 = 0 := by
    rw [← (mask_shape m).1,projection,Nat.and_assoc]
    rw [show 4064 &&& 15 = 0 by decide,Nat.and_zero]
  fin_cases k <;> simp [attachFrame,hasFrame,Nat.and_or_distrib_right,hm] <;> decide

set_option maxHeartbeats 4000000 in
private theorem valid_support (a : Nat → Fin 5) (hv : Valid (innerLines 19 a)) :
    supports (fun m => a m.val) := by
  intro i hi
  obtain ⟨hio,hil⟩ := List.mem_range'_1.mp hi
  have hmem : i ∈ (List.range' 5 7).toFinset :=
    List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  obtain ⟨n,hn,hnbit⟩ := hv.2.2.2.2.1 i hmem
  obtain ⟨hnm,hcount⟩ := Finset.mem_filter.mp hn
  have hnl : n ∈ innerLines 19 a := List.mem_toFinset.mp hnm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hnl
  let m : Line := ⟨u,List.mem_toFinset.mpr hu⟩
  have hib : i ≥ 5 := by omega
  have hbit : m.val.testBit i = true := (attached_bit (m := m) (k := a u) hib) ▸ hnbit
  refine ⟨m,?_,hbit⟩
  change a u ≠ 4
  intro h4
  have hp : count12 u = 2 := by
    rcases (mask_shape m).2 with ht | hp
    · have ht' : u = 224 := ht
      change u.testBit i = true at hbit
      rw [ht'] at hbit
      have hh : (224 : Nat).testBit i = false := Nat.testBit_lt_two_pow
        ((by decide : 224 < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by decide) hio))
      rw [hh] at hbit
      exact Bool.noConfusion hbit
    · exact hp
  change 3 ≤ count12 (attachFrame u (a u)) at hcount
  have hh : attachFrame u (a u) = u := by simp [attachFrame,h4]
  rw [hh,hp] at hcount
  exact (by decide : ¬ 3 ≤ 2) hcount

private theorem row_eligible {r : Template} {a b : Labels} (he : extendsLabel a b)
    (hr : r.blocks = output b) (ht : r.attached = decide (b soleTriple ≠ 4))
    (hs : supports a) :
     ∀ i ∈ List.range 12, needsBlock r i = true →
       ∃ m ∈ r.blocks, m ∈ output a ∧ eligible r i m = true := by
  intro i hi hn
  have hi12 := List.mem_range.mp hi
  have finish (m : Line) (ha : a m ≠ 4) (hbit : (attachFrame m.val (a m)).testBit i = true)
      (hel : tripleAt r i = false ∨ m = soleTriple) :
      ∃ n ∈ r.blocks, n ∈ output a ∧ eligible r i n = true := by
    refine ⟨_,?_,(output_mem a _).mpr ⟨m,rfl⟩,?_⟩
    · rw [hr]
      exact (output_mem b _).mpr ⟨m,by rw [he.2.1 m ha]⟩
    · simp only [eligible,(hasFrame_attach m _).mpr ha,hbit,projection_attach,Bool.true_and]
      rcases hel with hx | hx
      · simp [hx]
      · subst m
        simp [soleTriple]
  by_cases htr : tripleAt r i = true
  · simp only [tripleAt,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq,hr] at htr
    obtain ⟨hf,x,hx,hxp,hxb⟩ := htr
    obtain ⟨m,rfl⟩ := (output_mem b x).mp hx
    rw [projection_attach] at hxp
    have hm : m = soleTriple := Subtype.ext hxp
    subst m
    have hb : b soleTriple ≠ 4 := by
      intro heq
      simp only [attached_frame_bit soleTriple _ i hf,decide_eq_true_eq,heq] at hxb
      omega
    have ha := he.2.2.1 ▸ hb
    exact finish soleTriple ha (by rwa [← he.2.2.1]) (Or.inr rfl)
  have hordinary (m : Line) : tripleAt r i = false ∨ m = soleTriple :=
    Or.inl (Bool.eq_false_iff.mpr htr)
  by_cases hf : i < 4
  · simp only [needsBlock,if_pos hf,hr,List.any_eq_true] at hn
    obtain ⟨x,hx,hbit⟩ := hn
    obtain ⟨m,rfl⟩ := (output_mem b x).mp hx
    rw [attached_frame_bit m (b m) i hf, decide_eq_true_eq] at hbit
    have hb : b m ≠ 4 := fun e => by rw [e] at hbit; omega
    obtain ⟨n,hn'⟩ := (he.2.2.2 _ hb).mpr ⟨m,rfl⟩
    have ha : a n ≠ 4 := hn' ▸ hb
    exact finish n ha (by rw [attached_frame_bit n (a n) i hf,hn',decide_eq_true_eq]; exact hbit) (hordinary n)
  · simp only [needsBlock,if_neg hf,ht,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hn
    rcases hn with ho | ⟨hattach,hi5⟩
    · obtain ⟨m,hm,hbit⟩ := hs i (List.mem_range'_1.mpr ⟨ho,by omega⟩)
      exact finish m hm (by rwa [attached_bit (by omega)]) (hordinary m)
    · have ha : a soleTriple ≠ 4 := he.2.2.1 ▸ hattach
      by_cases h : 8 ≤ i
      · obtain ⟨m,hm,hbit⟩ := hs i (List.mem_range'_1.mpr ⟨h,by omega⟩)
        exact finish m hm (by rwa [attached_bit hi5]) (hordinary m)
      · exact finish soleTriple ha (by rw [attached_bit hi5]; interval_cases i <;> decide) (hordinary soleTriple)

private theorem template_finish {r : Template} {a b : Labels}
    (ht : checkTemplate r = true) (hr : r.blocks = output b)
    (htr : r.attached = decide (b soleTriple ≠ 4))
    (hab : extendsLabel a b) (hs : supports a) :
    ∃ cs, checkColors (output a) cs = true ∧ ∀ c ∈ cs.flatten, c < 4096 := by
  apply template_sound ht (output_unique a)
  · rw [hr]
    exact output_shrink hab
  · intro n hn
    obtain ⟨m,rfl⟩ := (output_mem a n).mp hn
    exact ⟨_,hr.symm ▸ (output_mem b _).mpr ⟨m,rfl⟩,by rw [projection_attach,projection_attach]⟩
  · exact row_eligible hab hr htr hs

private theorem valid_compatible (a : Nat → Fin 5) (hv : Valid (innerLines 19 a)) :
    compatible (fun m => a m.val) := by
  intro m n hne heq hg
  change a m.val = a n.val at heq
  change a m.val ≠ 4 at hg
  by_contra! hh
  have hk : (a m.val).val < 4 := by
    have hne := fun h => hg (Fin.ext h)
    have hlt := (a m.val).isLt
    omega
  have hbit : ∃ j, (m.val &&& n.val).testBit j = true := by
    by_contra! hn
    apply hh
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (hn i)
  obtain ⟨i,hi⟩ := hbit
  have hi' : 5 ≤ i := by
    by_contra! hlo
    have h := congrArg (fun q : Nat => q.testBit i) (mask_shape m).1
    have hmask : (4064 : Nat).testBit i = false := by interval_cases i <;> decide
    simp only [projection,Nat.testBit_and,hmask,Bool.and_false] at h
    simp [Nat.testBit_and,← h] at hi
  let x := attachFrame m.val (a m.val)
  let y := attachFrame n.val (a n.val)
  have hb1 : (x &&& y).testBit i = true := by
    rwa [Nat.testBit_and,attached_bit hi',attached_bit hi',← Nat.testBit_and]
  have hb2 : (x &&& y).testBit (a m.val).val = true := by
    change (attachFrame m.val (a m.val) &&& attachFrame n.val (a n.val)).testBit (a m.val).val = true
    rw [← heq,Nat.testBit_and,attached_frame_bit m _ _ hk,attached_frame_bit n _ _ hk]
    simp
  have hsub : ({i,(a m.val).val} : Finset Nat) ⊆ (x &&& y).bitIndices.toFinset := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simpa using ‹(x &&& y).testBit _ = true›
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega),List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup] at hcard
  have hx : x ∈ (innerLines 19 a).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp m.property))
  have hy : y ∈ (innerLines 19 a).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp n.property))
  have hxy : x ≠ y := by
    intro h
    apply hne
    exact Subtype.ext ((projection_attach m _).symm.trans ((congrArg projection h).trans (projection_attach n _)))
  have h := hv.2.1 _ hx _ hy hxy
  exact (Nat.not_succ_le_self 1) (hcard.trans h)


private def edges : List Nat := [288, 544, 1056, 2080, 320, 576, 1088, 2112, 384, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072]

private def xyWords : List Nat := [205163983024656, 188671308608016, 204133190873616, 171147842040336, 186609724305936, 170117049889296, 205099558515216, 188606884098576, 203037974213136, 153559950963216, 185514507645456, 152529158812176, 204004341854736, 171018993021456, 202973549703696, 153495526453776, 167926616568336, 151433942151696, 186416450777616, 169923776360976, 185385658626576, 152400309793296, 167862192058896, 151369517642256, 205163731366416, 188671056949776, 204132939215376, 171147590382096, 186609472647696, 170116798231056, 205099306856976, 188606632440336, 203037722554896, 153559699304976, 185514255987216, 152528907153936, 204004090196496, 171018741363216, 202973298045456, 153495274795536, 167926364910096, 151433690493456, 186416199119376, 169923524702736, 185385406968336, 152400058135056, 167861940400656, 151369265984016, 205163967296016, 188671292879376, 204133175144976, 171147826311696, 186609708577296, 170117034160656, 205099542786576, 188606868369936, 203037958484496, 153559935234576, 185514491916816, 152529143083536, 204004326126096, 171018977292816, 202973533975056, 153495510725136, 167926600839696, 151433926423056, 186416435048976, 169923760632336, 185385642897936, 152400294064656, 167862176330256, 151369501913616, 205163463979536, 188670789562896, 204132671828496, 171147322995216, 186609205260816, 170116530844176, 205099039470096, 188606365053456, 203037455168016, 153559431918096, 185513988600336, 152528639767056, 204003822809616, 171018473976336, 202973030658576, 153495007408656, 167926097523216, 151433423106576, 186415931732496, 169923257315856, 185385139581456, 152399790748176, 167861673013776, 151368998597136, 205163699909136, 188671025492496, 204132907758096, 171147558924816, 186609441190416, 170116766773776, 205099275399696, 188606600983056, 203037691097616, 153559667847696, 185514224529936, 152528875696656, 204004058739216, 171018709905936, 202973266588176, 153495243338256, 167926333452816, 151433659036176, 186416167662096, 169923493245456, 185385375511056, 152400026677776, 167861908943376, 151369234526736, 205163448250896, 188670773834256, 204132656099856, 171147307266576, 186609189532176, 170116515115536, 205099023741456, 188606349324816, 203037439439376, 153559416189456, 185513972871696, 152528624038416, 204003807080976, 171018458247696, 202973014929936, 153494991680016, 167926081794576, 151433407377936, 186415916003856, 169923241587216, 185385123852816, 152399775019536, 167861657285136, 151368982868496]

private def edgeImageBits : Nat := 0x635ee8440110c8531d0952d8f6c1d108043290c74a14b6b1ee8c00208c8629d0a4adaf645d010023310a75212b7b1b08b82200ca621d2a42ded6460e10403314875250b63a0d7c40118885399095a99073db108062290e64a16a7320d8bc03088872990b4a9d0645af18022390a65a12a831cf8b423008a72192b42a0e645ed18402394865a50a6ba2c7c002184863950a5a5b173d9010061310e5521697362c83c03104873150b525d16c18f18041390c55a1498b5cf83043004c72154b4262e6c1ec18801398855a9097c22c6b822180a63912a5a1f18358e10460314e45256883e2c73423100a73112b522117b98d18440394c45a5488be0d73043080c72914b4a2307b9ac18820398a45a928635ee8448531c0110d0952d8f6c1d1290c7080434a14b6b1ee8c08629c0208d0a4adaf645d0310a7100235212b7b1b08b8a621c2200d2a42ded6460e31487104035250b63a0d7c48539801189095a99073db1290e6080624a16a7320d8bc87298030890b4a9d0645af390a6180225a12a831cf8b4a7218230092b42a0e645ed39486184025a50a6ba2c7c086394021850a5a5b173d90310e510061521697362c83c87314031050b525d16c18f390c5180415a1498b5cf830c7214430054b4262e6c1ec39885188015a9097c22c6b8a6390221812a5a1f18358e314e4104605256883e2c734a7310231012b522117b98d394c4184405a5488be0d730c7290430814b4a2307b9ac398a4188205a928635ee8440110d0952c8531d8f6c1d1080434a14b290c76b1ee8c00208d0a4ac8629daf645d0100235212b310a77b1b08b82200d2a42ca621ded6460e104035250b3148763a0d7c401189095a8853999073db1080624a16a290e67320d8bc030890b4a887299d0645af180225a12a390a6831cf8b4230092b428a721a0e645ed184025a50a394866ba2c7c0021850a5a486395b173d901006152169310e57362c83c031050b52487315d16c18f180415a149390c58b5cf830430054b424c72162e6c1ec188015a909398857c22c6b8221812a5a0a6391f18358e1046052568314e483e2c734231012b520a7312117b98d184405a548394c48be0d730430814b4a0c7292307b9ac188205a928398a4635ee8450952c0110c8531d8f6c1d14a14b08043290c76b1ee8c10a4ac0208c8629daf645d05212b10023310a77b1b08b92a42c2200ca621ded6460e5250b104033148763a0d7c5095a801188853999073db14a16a08062290e67320d8bd0b4a80308887299d0645af5a12a18022390a6831cf8b52b42823008a721a0e645ed5a50a18402394866ba2c7c10a5a40218486395b173d905216910061310e57362c83d0b5240310487315d16c18f5a14918041390c58b5cf8314b42443004c72162e6c1ec5a90918801398857c22c6b92a5a022180a6391f18358e5256810460314e483e2c7352b52023100a7312117b98d5a54818440394c48be0d7314b4a043080c7292307b9ac5a92818820398a4635ee8448531d0952c0110d8f6c1d1290c74a14b080436b1ee8c08629d0a4ac0208daf645d0310a75212b100237b1b08b8a621d2a42c2200ded6460e314875250b1040363a0d7c485399095a8011899073db1290e64a16a080627320d8bc872990b4a803089d0645af390a65a12a18022831cf8b4a72192b4282300a0e645ed394865a50a184026ba2c7c0863950a5a402185b173d90310e552169100617362c83c873150b52403105d16c18f390c55a149180418b5cf830c72154b424430062e6c1ec398855a909188017c22c6b8a63912a5a022181f18358e314e4525681046083e2c734a73112b52023102117b98d394c45a548184408be0d730c72914b4a043082307b9ac398a45a92818820635ee8450952c8531c0110d8f6c1d14a14b290c7080436b1ee8c10a4ac8629c0208daf645d05212b310a7100237b1b08b92a42ca621c2200ded6460e5250b314871040363a0d7c5095a885398011899073db14a16a290e6080627320d8bd0b4a88729803089d0645af5a12a390a618022831cf8b52b428a72182300a0e645ed5a50a39486184026ba2c7c10a5a48639402185b173d9052169310e5100617362c83d0b5248731403105d16c18f5a149390c5180418b5cf8314b424c7214430062e6c1ec5a90939885188017c22c6b92a5a0a639022181f18358e52568314e41046083e2c7352b520a731023102117b98d5a548394c4184408be0d7314b4a0c729043082307b9ac5a928398a418820

private def matchingWords : List Nat := [0, 1, 2, 4, 8, 16, 18, 20, 24, 32, 33, 36, 40, 64, 65, 66, 72, 128, 129, 130, 132, 256, 258, 260, 264, 288, 292, 296, 320, 322, 328, 384, 386, 388, 512, 513, 516, 520, 528, 532, 536, 576, 577, 584, 640, 641, 644, 1024, 1025, 1026, 1032, 1040, 1042, 1048, 1056, 1057, 1064, 1152, 1153, 1154, 2048, 2049, 2050, 2052, 2064, 2066, 2068, 2080, 2081, 2084, 2112, 2113, 2114, 4096, 4100, 4104, 4160, 4168, 4224, 4228, 5120, 5128, 5248, 6144, 6148, 6208, 8192, 8194, 8200, 8224, 8232, 8320, 8322, 8704, 8712, 8832, 10240, 10242, 10272, 16384, 16386, 16388, 16416, 16420, 16448, 16450, 16896, 16900, 16960, 17408, 17410, 17440, 32768, 32769, 32776, 32784, 32792, 32896, 32897, 33024, 33032, 33152, 34816, 34817, 34832, 49152, 65536, 65537, 65540, 65552, 65556, 65600, 65601, 65792, 65796, 65856, 66560, 66561, 66576, 73728, 131072, 131073, 131074, 131088, 131090, 131104, 131105, 131328, 131330, 131360, 131584, 131585, 131600, 135168]

private def orbitBytes : List (Nat × Nat × Nat) := [
  (0, 0, 0),
  (1, 288, 0),
  (2, 544, 0),
  (4, 1056, 0),
  (8, 2080, 0),
  (16, 320, 0),
  (18, 864, 0),
  (20, 1376, 0),
  (24, 2400, 0),
  (32, 576, 0),
  (33, 864, 0),
  (36, 1632, 0),
  (40, 2656, 0),
  (64, 1088, 0),
  (65, 1376, 0),
  (66, 1632, 0),
  (72, 3168, 0),
  (128, 2112, 0),
  (129, 2400, 0),
  (130, 2656, 0),
  (132, 3168, 0),
  (256, 384, 0),
  (258, 928, 0),
  (260, 1440, 0),
  (264, 2464, 0),
  (288, 960, 0),
  (292, 2016, 0),
  (296, 3040, 0),
  (320, 1472, 0),
  (322, 2016, 0),
  (328, 3552, 0),
  (384, 2496, 0),
  (386, 3040, 0),
  (388, 3552, 0),
  (512, 640, 0),
  (513, 928, 0),
  (516, 1696, 0),
  (520, 2720, 0),
  (528, 960, 0),
  (532, 2016, 0),
  (536, 3040, 0),
  (576, 1728, 0),
  (577, 2016, 0),
  (584, 3808, 0),
  (640, 2752, 0),
  (641, 3040, 0),
  (644, 3808, 0),
  (1024, 1152, 0),
  (1025, 1440, 0),
  (1026, 1696, 0),
  (1032, 3232, 0),
  (1040, 1472, 0),
  (1042, 2016, 0),
  (1048, 3552, 0),
  (1056, 1728, 0),
  (1057, 2016, 0),
  (1064, 3808, 0),
  (1152, 3264, 0),
  (1153, 3552, 0),
  (1154, 3808, 0),
  (2048, 2176, 0),
  (2049, 2464, 0),
  (2050, 2720, 0),
  (2052, 3232, 0),
  (2064, 2496, 0),
  (2066, 3040, 0),
  (2068, 3552, 0),
  (2080, 2752, 0),
  (2081, 3040, 0),
  (2084, 3808, 0),
  (2112, 3264, 0),
  (2113, 3552, 0),
  (2114, 3808, 0),
  (4096, 768, 0),
  (4100, 1824, 0),
  (4104, 2848, 0),
  (4160, 1856, 0),
  (4168, 3936, 0),
  (4224, 2880, 0),
  (4228, 3936, 0),
  (5120, 1920, 0),
  (5128, 4000, 0),
  (5248, 4032, 0),
  (6144, 2944, 0),
  (6148, 4000, 0),
  (6208, 4032, 0),
  (8192, 1280, 0),
  (8194, 1824, 0),
  (8200, 3360, 0),
  (8224, 1856, 0),
  (8232, 3936, 0),
  (8320, 3392, 0),
  (8322, 3936, 0),
  (8704, 1920, 0),
  (8712, 4000, 0),
  (8832, 4032, 0),
  (10240, 3456, 0),
  (10242, 4000, 0),
  (10272, 4032, 0),
  (16384, 2304, 0),
  (16386, 2848, 0),
  (16388, 3360, 0),
  (16416, 2880, 0),
  (16420, 3936, 0),
  (16448, 3392, 0),
  (16450, 3936, 0),
  (16896, 2944, 0),
  (16900, 4000, 0),
  (16960, 4032, 0),
  (17408, 3456, 0),
  (17410, 4000, 0),
  (17440, 4032, 0),
  (32768, 1536, 0),
  (32769, 1824, 0),
  (32776, 3616, 0),
  (32784, 1856, 0),
  (32792, 3936, 0),
  (32896, 3648, 0),
  (32897, 3936, 0),
  (33024, 1920, 0),
  (33032, 4000, 0),
  (33152, 4032, 0),
  (34816, 3712, 0),
  (34817, 4000, 0),
  (34832, 4032, 0),
  (49152, 3840, 0),
  (65536, 2560, 0),
  (65537, 2848, 0),
  (65540, 3616, 0),
  (65552, 2880, 0),
  (65556, 3936, 0),
  (65600, 3648, 0),
  (65601, 3936, 0),
  (65792, 2944, 0),
  (65796, 4000, 0),
  (65856, 4032, 0),
  (66560, 3712, 0),
  (66561, 4000, 0),
  (66576, 4032, 0),
  (73728, 3840, 0),
  (131072, 3072, 0),
  (131073, 3360, 0),
  (131074, 3616, 0),
  (131088, 3392, 0),
  (131090, 3936, 0),
  (131104, 3648, 0),
  (131105, 3936, 0),
  (131328, 3456, 0),
  (131330, 4000, 0),
  (131360, 4032, 0),
  (131584, 3712, 0),
  (131585, 4000, 0),
  (131600, 4032, 0),
  (135168, 3840, 0)
]

private def routeRows0 : List (Bool × List Nat × Nat × Nat) := [
(false, [77, 0, 0, 0], 0xba9876543210, 0),
  (false, [125, 0, 0, 0], 0xba9876543210, 1),
  (false, [26, 40, 0, 0], 0xba9876543210, 2),
  (false, [26, 43, 0, 0], 0xba9876543210, 3),
  (false, [26, 77, 0, 0], 0xba9876543210, 4),
  (false, [26, 82, 0, 0], 0xba9876543210, 5),
  (false, [26, 105, 0, 0], 0xba9876543210, 6),
  (false, [26, 108, 0, 0], 0xba9876543210, 7),
  (false, [26, 125, 0, 0], 0xba9876543210, 8),
  (false, [77, 92, 0, 0], 0xba9876543210, 9),
  (false, [77, 95, 0, 0], 0xba9876543210, 10),
  (false, [77, 97, 0, 0], 0xb9a857643201, 10),
  (false, [77, 98, 0, 0], 0xba9876543210, 11),
  (false, [77, 125, 0, 0], 0xba9876543210, 12),
  (false, [77, 144, 0, 0], 0xba9876543210, 13),
  (false, [77, 148, 0, 0], 0xba9876543210, 14),
  (false, [125, 139, 0, 0], 0xba9876543210, 15),
  (false, [26, 40, 58, 0], 0xba9876543210, 16),
  (false, [26, 40, 59, 0], 0xba9876543210, 17),
  (false, [26, 40, 82, 0], 0xba9876543210, 18),
  (false, [26, 40, 92, 0], 0xba9876543210, 19),
  (false, [26, 40, 97, 0], 0xba9876543210, 20),
  (false, [26, 40, 105, 0], 0xab9867543201, 20),
  (false, [26, 40, 110, 0], 0xab9867543201, 19)
]

private def routeRows24 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 40, 125, 0], 0xba9876543210, 21),
  (false, [26, 40, 141, 0], 0xba9876543210, 22),
  (false, [26, 40, 153, 0], 0xba9876543210, 23),
  (false, [26, 42, 53, 0], 0xba9876543210, 24),
  (false, [26, 42, 81, 0], 0xba9876543210, 25),
  (false, [26, 42, 82, 0], 0xba8975643201, 25),
  (false, [26, 42, 83, 0], 0xba9876543210, 26),
  (false, [26, 42, 110, 0], 0xba9876543210, 27),
  (false, [26, 42, 125, 0], 0xba9876543210, 28),
  (false, [26, 43, 52, 0], 0xb8a976543021, 24),
  (false, [26, 43, 58, 0], 0xb9a875643120, 17),
  (false, [26, 43, 59, 0], 0x98ab57643102, 24),
  (false, [26, 43, 65, 0], 0x8b9a75643012, 17),
  (false, [26, 43, 82, 0], 0xba9876543210, 29),
  (false, [26, 43, 83, 0], 0xba9876543210, 30),
  (false, [26, 43, 92, 0], 0xba9876543210, 31),
  (false, [26, 43, 97, 0], 0xba9876543210, 32),
  (false, [26, 43, 110, 0], 0xba9876543210, 33),
  (false, [26, 43, 118, 0], 0xba9876543210, 34),
  (false, [26, 43, 123, 0], 0xba9876543210, 35),
  (false, [26, 43, 124, 0], 0x89ab56743201, 34),
  (false, [26, 43, 125, 0], 0xba9876543210, 36),
  (false, [26, 43, 137, 0], 0x89ab56743201, 32),
  (false, [26, 43, 138, 0], 0x89ab56743201, 31)
]

private def routeRows48 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 139, 0], 0xba9876543210, 37),
  (false, [26, 43, 141, 0], 0x89ab56743201, 30),
  (false, [26, 43, 144, 0], 0x89ab56743201, 29),
  (false, [26, 43, 153, 0], 0xba9876543210, 38),
  (false, [26, 77, 92, 0], 0xba9876543210, 39),
  (false, [26, 77, 95, 0], 0xba9876543210, 40),
  (false, [26, 77, 97, 0], 0xba9876543210, 41),
  (false, [26, 77, 106, 0], 0xba9876543210, 42),
  (false, [26, 77, 110, 0], 0xba9876543210, 43),
  (false, [26, 77, 118, 0], 0xba9876543210, 44),
  (false, [26, 77, 123, 0], 0xb98a57643120, 40),
  (false, [26, 77, 124, 0], 0xba9876543210, 45),
  (false, [26, 77, 125, 0], 0xba9876543210, 46),
  (false, [26, 77, 137, 0], 0xba9876543210, 47),
  (false, [26, 77, 138, 0], 0xba9876543210, 48),
  (false, [26, 77, 139, 0], 0xba9876543210, 49),
  (false, [26, 77, 144, 0], 0xba9876543210, 50),
  (false, [26, 77, 151, 0], 0xba9876543210, 51),
  (false, [26, 77, 152, 0], 0xba9876543210, 52),
  (false, [26, 78, 110, 0], 0xba9876543210, 53),
  (false, [26, 78, 137, 0], 0xba9876543210, 54),
  (false, [26, 78, 138, 0], 0xba9876543210, 55),
  (false, [26, 82, 94, 0], 0xba9876543210, 56),
  (false, [26, 82, 97, 0], 0xba9876543210, 57)
]

private def routeRows72 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 82, 105, 0], 0xba9876543210, 58),
  (false, [26, 82, 108, 0], 0xba9876543210, 59),
  (false, [26, 82, 116, 0], 0xb98a57643120, 57),
  (false, [26, 82, 123, 0], 0xb98a57643120, 41),
  (false, [26, 82, 124, 0], 0xb89a56743120, 44),
  (false, [26, 82, 125, 0], 0xba9876543210, 60),
  (false, [26, 82, 129, 0], 0xba9876543210, 61),
  (false, [26, 82, 132, 0], 0xba9876543210, 62),
  (false, [26, 82, 139, 0], 0xba9876543210, 63),
  (false, [26, 82, 144, 0], 0xba9876543210, 64),
  (false, [26, 82, 151, 0], 0xba9876543210, 65),
  (false, [26, 82, 152, 0], 0xba9876543210, 66),
  (false, [26, 105, 116, 0], 0xb98a57643120, 66),
  (false, [26, 105, 123, 0], 0xb98a57643120, 52),
  (false, [26, 105, 137, 0], 0xba9876543210, 67),
  (false, [26, 105, 138, 0], 0xba9876543210, 68),
  (false, [26, 105, 139, 0], 0xba9876543210, 69),
  (false, [26, 106, 132, 0], 0xba9876543210, 70),
  (false, [26, 108, 116, 0], 0xb98a57643120, 65),
  (false, [26, 108, 118, 0], 0xb89a56743120, 64),
  (false, [26, 108, 123, 0], 0xb98a57643120, 51),
  (false, [26, 108, 124, 0], 0xb89a56743120, 50),
  (false, [26, 108, 137, 0], 0xba8967543120, 68),
  (false, [26, 108, 138, 0], 0xba9876543210, 71)
]

private def routeRows96 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 108, 139, 0], 0xba9876543210, 72),
  (false, [26, 108, 141, 0], 0xb8a965743120, 70),
  (false, [26, 108, 144, 0], 0xba9876543210, 73),
  (false, [26, 108, 153, 0], 0xba9876543210, 74),
  (false, [26, 125, 132, 0], 0xb98a57643120, 74),
  (false, [26, 125, 137, 0], 0xba8967543120, 69),
  (false, [26, 125, 138, 0], 0xba8967543120, 72),
  (false, [26, 125, 139, 0], 0xba9876543210, 75),
  (false, [74, 92, 123, 0], 0xba9876543210, 76),
  (false, [74, 92, 124, 0], 0xba9876543210, 77),
  (false, [74, 95, 123, 0], 0xba8967543120, 77),
  (false, [74, 95, 124, 0], 0xba9876543210, 78),
  (false, [77, 89, 123, 0], 0xb9a875643201, 77),
  (false, [77, 89, 124, 0], 0xb9a875643201, 76),
  (false, [77, 92, 103, 0], 0xba9876543210, 79),
  (false, [77, 92, 107, 0], 0xba9876543210, 80),
  (false, [77, 92, 111, 0], 0xb9a875643201, 80),
  (false, [77, 92, 119, 0], 0xb98a57643021, 78),
  (false, [77, 92, 123, 0], 0xba9876543210, 81),
  (false, [77, 92, 124, 0], 0xb9a875643201, 81),
  (false, [77, 92, 125, 0], 0xba9876543210, 82),
  (false, [77, 92, 130, 0], 0xba9876543210, 83),
  (false, [77, 92, 134, 0], 0xba9876543210, 84),
  (false, [77, 92, 137, 0], 0xba9876543210, 85)
]

private def routeRows120 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 92, 138, 0], 0xba9876543210, 86),
  (false, [77, 92, 146, 0], 0xa8b976543102, 83),
  (false, [77, 92, 149, 0], 0xb9a875643201, 84),
  (false, [77, 92, 151, 0], 0xb9a875643201, 86),
  (false, [77, 92, 152, 0], 0xb9a875643201, 85),
  (false, [77, 93, 118, 0], 0xb9a857643201, 78),
  (false, [77, 93, 121, 0], 0xb8a956743102, 77),
  (false, [77, 95, 103, 0], 0xab9875643120, 80),
  (false, [77, 95, 110, 0], 0xba9876543210, 87),
  (false, [77, 95, 111, 0], 0x9ab865743012, 80),
  (false, [77, 95, 119, 0], 0xb89a56743012, 77),
  (false, [77, 95, 123, 0], 0xba9876543210, 88),
  (false, [77, 95, 124, 0], 0xb8a965743102, 81),
  (false, [77, 95, 125, 0], 0xba9876543210, 89),
  (false, [77, 95, 130, 0], 0xab8975643120, 84),
  (false, [77, 95, 134, 0], 0xba9876543210, 90),
  (false, [77, 95, 137, 0], 0xba9876543210, 91),
  (false, [77, 95, 138, 0], 0xba9876543210, 92),
  (false, [77, 95, 144, 0], 0xba9876543210, 93),
  (false, [77, 95, 146, 0], 0xa8b956743102, 92),
  (false, [77, 95, 148, 0], 0xba9876543210, 94),
  (false, [77, 95, 149, 0], 0xa8b956743102, 86),
  (false, [77, 97, 103, 0], 0x9ba876543021, 80),
  (false, [77, 97, 107, 0], 0xa9b867543102, 80)
]

private def routeRows144 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 97, 111, 0], 0xb9a857643201, 87),
  (false, [77, 97, 115, 0], 0xb98a75643021, 77),
  (false, [77, 97, 118, 0], 0xba8976543120, 81),
  (false, [77, 97, 121, 0], 0xba8976543120, 88),
  (false, [77, 97, 125, 0], 0xb9a857643201, 89),
  (false, [77, 97, 130, 0], 0xab8975643120, 86),
  (false, [77, 97, 134, 0], 0xab8975643120, 92),
  (false, [77, 97, 137, 0], 0xb9a857643201, 93),
  (false, [77, 97, 138, 0], 0xb9a857643201, 94),
  (false, [77, 97, 146, 0], 0xb9a857643201, 92),
  (false, [77, 97, 149, 0], 0xb9a857643201, 91),
  (false, [77, 97, 151, 0], 0xa8b967543102, 84),
  (false, [77, 97, 152, 0], 0xa8b967543102, 90),
  (false, [77, 98, 107, 0], 0xab9875643120, 87),
  (false, [77, 98, 110, 0], 0xba9876543210, 95),
  (false, [77, 98, 115, 0], 0xb98a75643021, 76),
  (false, [77, 98, 118, 0], 0xb98a75643021, 81),
  (false, [77, 98, 121, 0], 0xb89a65743012, 81),
  (false, [77, 98, 125, 0], 0xba9876543210, 96),
  (false, [77, 98, 130, 0], 0xab8975643120, 85),
  (false, [77, 98, 134, 0], 0xab8975643120, 91),
  (false, [77, 98, 137, 0], 0xba9876543210, 97),
  (false, [77, 98, 138, 0], 0x9b8a56743021, 93),
  (false, [77, 98, 144, 0], 0x98ba76543012, 93)
]

private def routeRows168 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 98, 148, 0], 0xa8b965743102, 97),
  (false, [77, 98, 151, 0], 0xa8b965743102, 91),
  (false, [77, 98, 152, 0], 0xa8b965743102, 85),
  (false, [77, 125, 139, 0], 0xba9876543210, 98),
  (false, [77, 125, 144, 0], 0xba9876543210, 99),
  (false, [77, 125, 146, 0], 0xba9876543210, 100),
  (false, [77, 125, 148, 0], 0xba9876543210, 101),
  (false, [77, 125, 149, 0], 0xba9876543210, 102),
  (false, [125, 139, 153, 0], 0xba9876543210, 103),
  (false, [6, 50, 68, 153], 0xba9876543210, 104),
  (false, [6, 50, 69, 153], 0x98ba67543201, 104),
  (false, [6, 50, 84, 146], 0xba9876543210, 105),
  (false, [6, 50, 84, 149], 0xba9876543210, 106),
  (false, [6, 50, 85, 146], 0x98ba67542301, 106),
  (false, [6, 50, 85, 149], 0xba9876543210, 107),
  (false, [6, 50, 98, 153], 0xba9876543210, 108),
  (false, [6, 55, 63, 153], 0xab9876543120, 104),
  (false, [6, 55, 84, 147], 0xba9876543210, 109),
  (false, [6, 55, 84, 150], 0xba9876543210, 110),
  (false, [6, 55, 96, 147], 0xba9876543210, 111),
  (false, [6, 55, 96, 150], 0xba9876543210, 112),
  (false, [6, 55, 96, 153], 0xba9876543210, 113),
  (false, [6, 56, 63, 153], 0x89ba67543021, 104),
  (false, [6, 56, 71, 147], 0xba9876543210, 114)
]

private def routeRows192 : List (Bool × List Nat × Nat × Nat) := [
  (false, [6, 56, 71, 150], 0xab8975643120, 114),
  (false, [6, 56, 71, 153], 0xba9876543210, 115),
  (false, [6, 56, 84, 147], 0xba9876543210, 116),
  (false, [6, 56, 84, 151], 0xba9876543210, 117),
  (false, [6, 56, 85, 147], 0xba9876543210, 118),
  (false, [6, 56, 85, 151], 0xba9876543210, 119),
  (false, [6, 56, 96, 147], 0xba9876543210, 120),
  (false, [6, 56, 96, 151], 0xba9876543210, 121),
  (false, [6, 56, 96, 153], 0xba9876543210, 122),
  (false, [6, 56, 122, 151], 0xba9876543210, 123),
  (false, [6, 56, 123, 147], 0xba9876543210, 124),
  (false, [6, 56, 123, 150], 0xba9876543210, 125),
  (false, [6, 56, 123, 153], 0xba9876543210, 126),
  (false, [6, 81, 96, 146], 0xba9876543210, 127),
  (false, [6, 81, 96, 149], 0xba9876543210, 128),
  (false, [6, 81, 98, 147], 0xba9876543210, 129),
  (false, [6, 81, 98, 151], 0xba9876543210, 130),
  (false, [6, 81, 122, 146], 0xba9876543210, 131),
  (false, [6, 81, 122, 151], 0xba9876543210, 132),
  (false, [6, 81, 123, 149], 0xba9876543210, 133),
  (false, [6, 81, 123, 150], 0xba9876543210, 134),
  (false, [6, 96, 109, 146], 0xba9876543210, 135),
  (false, [6, 96, 109, 149], 0xba9876543210, 136),
  (false, [6, 96, 111, 147], 0xba9876543210, 137)
]

private def routeRows216 : List (Bool × List Nat × Nat × Nat) := [
  (false, [6, 96, 111, 151], 0xba9876543210, 138),
  (false, [6, 96, 111, 153], 0xba9876543210, 139),
  (false, [6, 96, 136, 146], 0xba9876543210, 140),
  (false, [6, 96, 137, 149], 0xba9876543210, 141),
  (false, [6, 98, 109, 147], 0xab9876543120, 137),
  (false, [6, 98, 109, 151], 0xab9876543120, 138),
  (false, [6, 98, 109, 153], 0xab9876543120, 139),
  (false, [6, 98, 136, 151], 0xab8975643120, 141),
  (false, [6, 98, 137, 147], 0xba9876543210, 142),
  (false, [6, 98, 137, 150], 0xab8975643120, 142),
  (false, [6, 98, 137, 153], 0xba9876543210, 143),
  (false, [26, 40, 58, 72], 0xba9876543210, 144),
  (false, [26, 40, 58, 85], 0xba9876543210, 145),
  (false, [26, 40, 58, 97], 0xb9a875643120, 145),
  (false, [26, 40, 58, 105], 0x9ba857643102, 145),
  (false, [26, 40, 58, 122], 0xba9876543210, 146),
  (false, [26, 40, 58, 125], 0xba9876543210, 147),
  (false, [26, 40, 58, 131], 0xab9867543201, 146),
  (false, [26, 40, 58, 139], 0xab9867543201, 147),
  (false, [26, 40, 58, 142], 0xa9b865743021, 146),
  (false, [26, 40, 58, 153], 0xa9b865743021, 147),
  (false, [26, 40, 59, 71], 0xba9876543210, 148),
  (false, [26, 40, 59, 85], 0xba9876543210, 149),
  (false, [26, 40, 59, 96], 0xba9876543210, 150)
]

private def routeRows240 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 40, 59, 104], 0xab9867543201, 150),
  (false, [26, 40, 59, 123], 0xba9876543210, 151),
  (false, [26, 40, 59, 125], 0xba9876543210, 152),
  (false, [26, 40, 59, 132], 0xab9867543201, 151),
  (false, [26, 40, 59, 139], 0xab9867543201, 152),
  (false, [26, 40, 59, 141], 0xba9876543210, 153),
  (false, [26, 40, 59, 153], 0xba9876543210, 154),
  (false, [26, 40, 76, 97], 0xba9876543210, 155),
  (false, [26, 40, 76, 123], 0xba9876543210, 156),
  (false, [26, 40, 78, 110], 0xab8976543201, 156),
  (false, [26, 40, 78, 137], 0xab8976543201, 155),
  (false, [26, 40, 82, 97], 0xba9876543210, 157),
  (false, [26, 40, 82, 105], 0xab9867543201, 157),
  (false, [26, 40, 82, 123], 0xba9876543210, 158),
  (false, [26, 40, 82, 125], 0xba9876543210, 159),
  (false, [26, 40, 82, 132], 0xab9867543201, 158),
  (false, [26, 40, 82, 139], 0xab9867543201, 159),
  (false, [26, 40, 82, 141], 0xba9876543210, 160),
  (false, [26, 40, 82, 142], 0xba9876543210, 161),
  (false, [26, 40, 91, 105], 0xba9876543210, 162),
  (false, [26, 40, 91, 110], 0xba9876543210, 163),
  (false, [26, 40, 91, 142], 0xba9876543210, 164),
  (false, [26, 40, 92, 104], 0xba9876543210, 165),
  (false, [26, 40, 92, 109], 0xab9867542301, 163)
]

private def routeRows264 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 40, 92, 123], 0xba9876543210, 166),
  (false, [26, 40, 92, 125], 0xba9876543210, 167),
  (false, [26, 40, 92, 132], 0xba9876543210, 168),
  (false, [26, 40, 92, 137], 0xba9876543210, 169),
  (false, [26, 40, 92, 141], 0xba9876543210, 170),
  (false, [26, 40, 92, 153], 0xba9876543210, 171),
  (false, [26, 40, 96, 105], 0xba9876543210, 172),
  (false, [26, 40, 96, 110], 0xab9867542301, 165),
  (false, [26, 40, 96, 142], 0xba9876543210, 173),
  (false, [26, 40, 97, 104], 0xab9867542301, 172),
  (false, [26, 40, 97, 109], 0xab9867542301, 162),
  (false, [26, 40, 97, 118], 0xba9876543210, 174),
  (false, [26, 40, 97, 125], 0xba9876543210, 175),
  (false, [26, 40, 97, 132], 0xab8976542301, 169),
  (false, [26, 40, 97, 137], 0xba9876543210, 176),
  (false, [26, 40, 97, 141], 0xba9876543210, 177),
  (false, [26, 40, 97, 153], 0xba9876543210, 178),
  (false, [26, 40, 104, 142], 0xab9867543201, 173),
  (false, [26, 40, 105, 118], 0xab9867543201, 176),
  (false, [26, 40, 105, 123], 0xba8967542310, 169),
  (false, [26, 40, 105, 137], 0xab8976542301, 174),
  (false, [26, 40, 105, 139], 0xab9867543201, 175),
  (false, [26, 40, 105, 141], 0xab9867543201, 177),
  (false, [26, 40, 105, 153], 0xab9867543201, 178)
]

private def routeRows288 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 40, 109, 142], 0xab9867543201, 164),
  (false, [26, 40, 110, 118], 0xab9867543201, 169),
  (false, [26, 40, 110, 123], 0xab9867543201, 168),
  (false, [26, 40, 110, 132], 0xab8976542301, 166),
  (false, [26, 40, 110, 139], 0xab9867543201, 167),
  (false, [26, 40, 110, 141], 0xab9867543201, 170),
  (false, [26, 40, 110, 153], 0xab9867543201, 171),
  (false, [26, 40, 125, 132], 0xab8976542301, 167),
  (false, [26, 40, 125, 137], 0xab8976542301, 175),
  (false, [26, 40, 125, 139], 0xba9876543210, 179),
  (false, [26, 40, 125, 141], 0xba9876543210, 180),
  (false, [26, 40, 125, 142], 0xab8976543201, 180),
  (false, [26, 40, 125, 153], 0xba9876543210, 181),
  (false, [26, 42, 52, 75], 0xba9876543210, 182),
  (false, [26, 42, 52, 78], 0xba8975643201, 182),
  (false, [26, 42, 52, 83], 0xba9857643021, 182),
  (false, [26, 42, 52, 125], 0xba9876543210, 183),
  (false, [26, 42, 53, 78], 0xba9876543210, 184),
  (false, [26, 42, 53, 83], 0xba9876543210, 185),
  (false, [26, 42, 53, 92], 0xba9876543210, 186),
  (false, [26, 42, 53, 97], 0xb89a67543201, 186),
  (false, [26, 42, 53, 100], 0xba9876543210, 187),
  (false, [26, 42, 53, 117], 0xb89a67543201, 185),
  (false, [26, 42, 53, 122], 0xb89a67543201, 184)
]

private def routeRows312 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 42, 53, 125], 0xba9876543210, 188),
  (false, [26, 42, 53, 139], 0xba9876543210, 189),
  (false, [26, 42, 53, 142], 0xb89a67543201, 187),
  (false, [26, 42, 53, 153], 0xb89a67543201, 188),
  (false, [26, 42, 75, 110], 0xba9876543210, 190),
  (false, [26, 42, 75, 138], 0xba9876543210, 191),
  (false, [26, 42, 78, 110], 0xba8975643201, 191),
  (false, [26, 42, 78, 138], 0xba8975643201, 190),
  (false, [26, 42, 81, 92], 0xba9876543210, 192),
  (false, [26, 42, 81, 97], 0xba9876543210, 193),
  (false, [26, 42, 81, 100], 0xba9876543210, 194),
  (false, [26, 42, 81, 117], 0xba9876543210, 195),
  (false, [26, 42, 81, 124], 0xb98a57642310, 192),
  (false, [26, 42, 81, 125], 0xba9876543210, 196),
  (false, [26, 42, 81, 129], 0xba9876543210, 197),
  (false, [26, 42, 81, 139], 0xba9876543210, 198),
  (false, [26, 42, 81, 144], 0xba9876543210, 199),
  (false, [26, 42, 82, 88], 0xba8975643201, 195),
  (false, [26, 42, 82, 97], 0xb9a856742301, 192),
  (false, [26, 42, 82, 100], 0xba8975643201, 197),
  (false, [26, 42, 82, 116], 0xba8975643201, 192),
  (false, [26, 42, 82, 124], 0xba8975643201, 193),
  (false, [26, 42, 82, 125], 0xba8975643201, 198),
  (false, [26, 42, 82, 129], 0xba8975643201, 194)
]

private def routeRows336 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 42, 82, 139], 0xba8975643201, 196),
  (false, [26, 42, 82, 144], 0xba8975643201, 199),
  (false, [26, 42, 83, 88], 0xba9876543210, 200),
  (false, [26, 42, 83, 92], 0xb8a965742310, 195),
  (false, [26, 42, 83, 110], 0xba9876543210, 201),
  (false, [26, 42, 83, 116], 0xb89a67542301, 195),
  (false, [26, 42, 83, 117], 0xba8975643201, 200),
  (false, [26, 42, 83, 125], 0xba9876543210, 202),
  (false, [26, 42, 83, 138], 0xba8975643201, 201),
  (false, [26, 42, 83, 139], 0xba8975643201, 202),
  (false, [26, 42, 83, 144], 0xba9876543210, 203),
  (false, [26, 42, 100, 138], 0xba9876543210, 204),
  (false, [26, 42, 109, 144], 0xb9a856743201, 204),
  (false, [26, 42, 110, 116], 0xb89a67542301, 199),
  (false, [26, 42, 110, 117], 0xb89a67542301, 203),
  (false, [26, 42, 110, 124], 0xb98a57642310, 199),
  (false, [26, 42, 110, 129], 0xba8975642301, 204),
  (false, [26, 42, 110, 139], 0xba9876543210, 205),
  (false, [26, 42, 110, 143], 0xb8a965742310, 204),
  (false, [26, 42, 110, 153], 0xb9a856743201, 205),
  (false, [26, 42, 125, 138], 0xba8975642301, 205),
  (false, [26, 42, 125, 139], 0xba9876543210, 206),
  (false, [26, 42, 125, 144], 0xb8a965742310, 205),
  (false, [26, 42, 125, 153], 0xb8a965742310, 206)
]

private def routeRows360 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 52, 78], 0xba8967543120, 185),
  (false, [26, 43, 52, 83], 0xba8967543120, 184),
  (false, [26, 43, 52, 91], 0xb8a976543021, 184),
  (false, [26, 43, 52, 96], 0xb8a976543021, 185),
  (false, [26, 43, 52, 118], 0xb8a976543021, 186),
  (false, [26, 43, 52, 123], 0xba8967543120, 186),
  (false, [26, 43, 52, 125], 0xb8a976543021, 189),
  (false, [26, 43, 52, 127], 0xba8967543120, 187),
  (false, [26, 43, 52, 139], 0xba8967543120, 188),
  (false, [26, 43, 52, 141], 0xb8a976543021, 187),
  (false, [26, 43, 52, 153], 0xb8a976543021, 188),
  (false, [26, 43, 58, 65], 0xb9a875643120, 148),
  (false, [26, 43, 58, 83], 0xb9a875643120, 150),
  (false, [26, 43, 58, 97], 0xb9a875643120, 149),
  (false, [26, 43, 58, 100], 0xa9b865743021, 150),
  (false, [26, 43, 58, 124], 0xb9a875643120, 151),
  (false, [26, 43, 58, 125], 0xb9a875643120, 152),
  (false, [26, 43, 58, 129], 0xb9a875643120, 153),
  (false, [26, 43, 58, 139], 0xb9a875643120, 154),
  (false, [26, 43, 58, 144], 0xa9b865743021, 151),
  (false, [26, 43, 58, 153], 0xa9b865743021, 152),
  (false, [26, 43, 59, 83], 0x9a8b56743012, 187),
  (false, [26, 43, 59, 96], 0x98ab57643102, 187),
  (false, [26, 43, 59, 123], 0x98ab57643102, 186)
]

private def routeRows384 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 59, 124], 0x9a8b56743012, 186),
  (false, [26, 43, 59, 125], 0x98ab57643102, 189),
  (false, [26, 43, 59, 127], 0x9a8b56743012, 185),
  (false, [26, 43, 59, 129], 0x9a8b56743012, 184),
  (false, [26, 43, 59, 139], 0x98ab57643102, 188),
  (false, [26, 43, 59, 141], 0x98ab57643102, 184),
  (false, [26, 43, 59, 143], 0x98ab57643102, 185),
  (false, [26, 43, 59, 153], 0x9a8b56743012, 188),
  (false, [26, 43, 61, 115], 0x9ab857643012, 114),
  (false, [26, 43, 61, 117], 0x8ba967543021, 114),
  (false, [26, 43, 61, 125], 0x8ba967543021, 115),
  (false, [26, 43, 65, 82], 0x8b9a75643012, 151),
  (false, [26, 43, 65, 91], 0x8b9a75643012, 153),
  (false, [26, 43, 65, 109], 0x8b9a75643012, 150),
  (false, [26, 43, 65, 118], 0x8a9b65743102, 151),
  (false, [26, 43, 65, 125], 0x8a9b65743102, 152),
  (false, [26, 43, 65, 137], 0x8b9a75643012, 149),
  (false, [26, 43, 65, 139], 0x8b9a75643012, 154),
  (false, [26, 43, 65, 141], 0x8a9b65743102, 150),
  (false, [26, 43, 65, 153], 0x8b9a75643012, 152),
  (false, [26, 43, 78, 110], 0xba9876543210, 207),
  (false, [26, 43, 78, 137], 0xba9876543210, 208),
  (false, [26, 43, 78, 138], 0xba9876543210, 209),
  (false, [26, 43, 80, 92], 0xba9876543210, 210)
]

private def routeRows408 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 80, 118], 0xba9876543210, 211),
  (false, [26, 43, 82, 97], 0xba9876543210, 212),
  (false, [26, 43, 82, 100], 0xba9876543210, 213),
  (false, [26, 43, 82, 123], 0xba9876543210, 214),
  (false, [26, 43, 82, 124], 0xba9876543210, 215),
  (false, [26, 43, 82, 125], 0xba9876543210, 216),
  (false, [26, 43, 82, 127], 0xba9876543210, 217),
  (false, [26, 43, 82, 129], 0xba9876543210, 218),
  (false, [26, 43, 82, 139], 0xba9876543210, 219),
  (false, [26, 43, 82, 141], 0xba9876543210, 220),
  (false, [26, 43, 82, 144], 0xba9876543210, 221),
  (false, [26, 43, 83, 92], 0xba9876543210, 222),
  (false, [26, 43, 83, 110], 0xba9876543210, 223),
  (false, [26, 43, 83, 115], 0xba9876543210, 224),
  (false, [26, 43, 83, 118], 0xba9876543210, 225),
  (false, [26, 43, 83, 125], 0xba9876543210, 226),
  (false, [26, 43, 83, 137], 0xba9876543210, 227),
  (false, [26, 43, 83, 138], 0xba9876543210, 228),
  (false, [26, 43, 83, 139], 0xba9876543210, 229),
  (false, [26, 43, 83, 141], 0xba9876543210, 230),
  (false, [26, 43, 83, 144], 0x89ab56742301, 220),
  (false, [26, 43, 91, 110], 0xba9876543210, 231),
  (false, [26, 43, 91, 144], 0x89ab56742301, 218),
  (false, [26, 43, 92, 109], 0xba9876543210, 232)
]

private def routeRows432 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 92, 123], 0xba9876543210, 233),
  (false, [26, 43, 92, 124], 0xba9876543210, 234),
  (false, [26, 43, 92, 125], 0xba9876543210, 235),
  (false, [26, 43, 92, 137], 0xba9876543210, 236),
  (false, [26, 43, 92, 138], 0xba9876543210, 237),
  (false, [26, 43, 92, 141], 0x89ab56742301, 228),
  (false, [26, 43, 92, 143], 0x89ab56742301, 209),
  (false, [26, 43, 92, 153], 0xba9876543210, 238),
  (false, [26, 43, 96, 110], 0xba9876543210, 239),
  (false, [26, 43, 96, 144], 0x89ab56742301, 217),
  (false, [26, 43, 97, 109], 0xba9876543210, 240),
  (false, [26, 43, 97, 115], 0xba9876543210, 241),
  (false, [26, 43, 97, 118], 0xba9876543210, 242),
  (false, [26, 43, 97, 125], 0xba9876543210, 243),
  (false, [26, 43, 97, 137], 0xba9876543210, 244),
  (false, [26, 43, 97, 138], 0x89ab56742301, 236),
  (false, [26, 43, 97, 141], 0x89ab56742301, 227),
  (false, [26, 43, 97, 143], 0x89ab56742301, 208),
  (false, [26, 43, 97, 153], 0xba9876543210, 245),
  (false, [26, 43, 100, 137], 0x89ab56742301, 240),
  (false, [26, 43, 100, 138], 0x89ab56742301, 232),
  (false, [26, 43, 109, 144], 0x89ab56742301, 213),
  (false, [26, 43, 110, 118], 0xba9876543210, 246),
  (false, [26, 43, 110, 123], 0xba9876543210, 247)
]

private def routeRows456 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 110, 124], 0x89ab56743201, 246),
  (false, [26, 43, 110, 127], 0x89ab56742301, 239),
  (false, [26, 43, 110, 129], 0x89ab56742301, 231),
  (false, [26, 43, 110, 139], 0xba9876543210, 248),
  (false, [26, 43, 110, 141], 0x89ab56742301, 223),
  (false, [26, 43, 110, 143], 0x89ab56742301, 207),
  (false, [26, 43, 110, 153], 0xba9876543210, 249),
  (false, [26, 43, 117, 137], 0x89ab56742301, 241),
  (false, [26, 43, 117, 141], 0x89ab56742301, 224),
  (false, [26, 43, 118, 138], 0x89ab56742301, 234),
  (false, [26, 43, 118, 139], 0xba9876543210, 250),
  (false, [26, 43, 118, 144], 0x89ab56742301, 215),
  (false, [26, 43, 118, 153], 0xba9876543210, 251),
  (false, [26, 43, 123, 138], 0x89ab56742301, 233),
  (false, [26, 43, 123, 139], 0xba9876543210, 252),
  (false, [26, 43, 123, 144], 0x89ab56742301, 214),
  (false, [26, 43, 123, 153], 0xba9876543210, 253),
  (false, [26, 43, 124, 137], 0x89ab56742301, 242),
  (false, [26, 43, 124, 139], 0x89ab56743201, 250),
  (false, [26, 43, 124, 141], 0x89ab56742301, 225),
  (false, [26, 43, 124, 142], 0x89ab56742301, 211),
  (false, [26, 43, 124, 153], 0x89ab56743201, 251),
  (false, [26, 43, 125, 137], 0x89ab56742301, 243),
  (false, [26, 43, 125, 138], 0x89ab56742301, 235)
]

private def routeRows480 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 43, 125, 139], 0xba9876543210, 254),
  (false, [26, 43, 125, 141], 0x89ab56742301, 226),
  (false, [26, 43, 125, 144], 0x89ab56742301, 216),
  (false, [26, 43, 125, 153], 0xba9876543210, 255),
  (false, [26, 43, 137, 144], 0x89ab56742301, 212),
  (false, [26, 43, 137, 153], 0x89ab56743201, 245),
  (false, [26, 43, 138, 141], 0x89ab56742301, 222),
  (false, [26, 43, 138, 142], 0x89ab56742301, 210),
  (false, [26, 43, 138, 153], 0x89ab56743201, 238),
  (false, [26, 43, 139, 141], 0x89ab56742301, 229),
  (false, [26, 43, 139, 144], 0x89ab56742301, 219),
  (false, [26, 43, 139, 153], 0xba9876543210, 256),
  (false, [26, 75, 105, 137], 0xba9876543210, 257),
  (false, [26, 75, 105, 138], 0xba9876543210, 258),
  (false, [26, 75, 108, 137], 0xba8967542310, 258),
  (false, [26, 75, 108, 138], 0xba9876543210, 259),
  (false, [26, 75, 110, 132], 0xba9876543210, 260),
  (false, [26, 76, 94, 123], 0xba9876543210, 261),
  (false, [26, 76, 94, 124], 0xba9876543210, 262),
  (false, [26, 76, 97, 116], 0xba9876543210, 263),
  (false, [26, 77, 92, 106], 0xba9876543210, 264),
  (false, [26, 77, 92, 109], 0xb9a875643120, 264),
  (false, [26, 77, 92, 123], 0xba9876543210, 265),
  (false, [26, 77, 92, 124], 0xb9a875643120, 265)
]

private def routeRows504 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 77, 92, 125], 0xba9876543210, 266),
  (false, [26, 77, 92, 137], 0xba9876543210, 267),
  (false, [26, 77, 92, 138], 0xba9876543210, 268),
  (false, [26, 77, 92, 151], 0xb9a875643120, 268),
  (false, [26, 77, 92, 152], 0xb9a875643120, 267),
  (false, [26, 77, 93, 118], 0xb8a965742130, 261),
  (false, [26, 77, 95, 110], 0xba9876543210, 269),
  (false, [26, 77, 95, 123], 0xba9876543210, 270),
  (false, [26, 77, 95, 124], 0xb8a965742130, 265),
  (false, [26, 77, 95, 125], 0xba9876543210, 271),
  (false, [26, 77, 95, 137], 0xba9876543210, 272),
  (false, [26, 77, 95, 138], 0xba9876543210, 273),
  (false, [26, 77, 95, 141], 0xba9876543210, 274),
  (false, [26, 77, 95, 144], 0xba9876543210, 275),
  (false, [26, 77, 96, 110], 0xba9876543210, 276),
  (false, [26, 77, 96, 144], 0xba9876543210, 277),
  (false, [26, 77, 97, 106], 0xba9876543210, 278),
  (false, [26, 77, 97, 109], 0xba9876543210, 279),
  (false, [26, 77, 97, 115], 0xb89a56741230, 262),
  (false, [26, 77, 97, 118], 0xba9876543210, 280),
  (false, [26, 77, 97, 125], 0xba9876543210, 281),
  (false, [26, 77, 97, 137], 0xba9876543210, 282),
  (false, [26, 77, 97, 138], 0xba9876543210, 283),
  (false, [26, 77, 97, 151], 0xba9876543210, 284)
]

private def routeRows528 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 77, 97, 152], 0xba9876543210, 285),
  (false, [26, 77, 100, 137], 0xba9876543210, 286),
  (false, [26, 77, 100, 138], 0xba9876543210, 287),
  (false, [26, 77, 106, 118], 0xba9876543210, 288),
  (false, [26, 77, 106, 123], 0xb98a57641320, 274),
  (false, [26, 77, 106, 124], 0xba9876543210, 289),
  (false, [26, 77, 106, 137], 0xba9876543210, 290),
  (false, [26, 77, 106, 138], 0xba9876543210, 291),
  (false, [26, 77, 106, 139], 0xba9876543210, 292),
  (false, [26, 77, 106, 141], 0xba9876543210, 293),
  (false, [26, 77, 106, 144], 0xba9876543210, 294),
  (false, [26, 77, 109, 144], 0xba9876543210, 295),
  (false, [26, 77, 110, 118], 0xba9876543210, 296),
  (false, [26, 77, 110, 123], 0xb98a57641320, 275),
  (false, [26, 77, 110, 124], 0xba9876543210, 297),
  (false, [26, 77, 110, 127], 0xba9876543210, 298),
  (false, [26, 77, 110, 129], 0xba9876543210, 299),
  (false, [26, 77, 110, 139], 0xba9876543210, 300),
  (false, [26, 77, 110, 151], 0xba9876543210, 301),
  (false, [26, 77, 110, 152], 0xba9876543210, 302),
  (false, [26, 77, 117, 137], 0xba9876543210, 303),
  (false, [26, 77, 117, 151], 0xba9876543210, 304),
  (false, [26, 77, 118, 138], 0xba9876543210, 305),
  (false, [26, 77, 118, 139], 0xba9876543210, 306)
]

private def routeRows552 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 77, 118, 144], 0xba9876543210, 307),
  (false, [26, 77, 118, 152], 0xba9876543210, 308),
  (false, [26, 77, 123, 138], 0xb98a57643120, 269),
  (false, [26, 77, 123, 139], 0xb98a57643120, 271),
  (false, [26, 77, 123, 144], 0xb98a57643120, 273),
  (false, [26, 77, 123, 152], 0xb98a57643120, 272),
  (false, [26, 77, 124, 137], 0xba9876543210, 309),
  (false, [26, 77, 124, 139], 0xba9876543210, 310),
  (false, [26, 77, 124, 142], 0xb89a56742130, 289),
  (false, [26, 77, 124, 151], 0xb89a56742130, 297),
  (false, [26, 77, 125, 137], 0xba9876543210, 311),
  (false, [26, 77, 125, 138], 0xba9876543210, 312),
  (false, [26, 77, 125, 139], 0xba9876543210, 313),
  (false, [26, 77, 125, 144], 0xba9876543210, 314),
  (false, [26, 77, 125, 151], 0xba9876543210, 315),
  (false, [26, 77, 125, 152], 0xba9876543210, 316),
  (false, [26, 77, 137, 144], 0xba9876543210, 317),
  (false, [26, 77, 137, 152], 0xba9876543210, 318),
  (false, [26, 77, 138, 142], 0xba9876543210, 319),
  (false, [26, 77, 138, 151], 0xba9876543210, 320),
  (false, [26, 77, 139, 144], 0xba9876543210, 321),
  (false, [26, 77, 139, 151], 0xba9876543210, 322),
  (false, [26, 77, 139, 152], 0xba9876543210, 323),
  (false, [26, 78, 94, 110], 0xba9876543210, 324)
]

private def routeRows576 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 78, 94, 137], 0xba9876543210, 325),
  (false, [26, 78, 94, 138], 0xba9876543210, 326),
  (false, [26, 78, 96, 110], 0xba9876543210, 327),
  (false, [26, 78, 97, 109], 0xba9876543210, 328),
  (false, [26, 78, 97, 137], 0xba9876543210, 329),
  (false, [26, 78, 97, 138], 0xba9876543210, 330),
  (false, [26, 78, 105, 137], 0xba9876543210, 331),
  (false, [26, 78, 105, 138], 0xba9876543210, 332),
  (false, [26, 78, 108, 137], 0xba9876543210, 333),
  (false, [26, 78, 108, 138], 0xba9876543210, 334),
  (false, [26, 78, 109, 144], 0xba9876543210, 335),
  (false, [26, 78, 110, 116], 0xba9876543210, 336),
  (false, [26, 78, 110, 123], 0xb98a57641320, 277),
  (false, [26, 78, 110, 124], 0xb89a56741320, 304),
  (false, [26, 78, 110, 129], 0xba9876543210, 337),
  (false, [26, 78, 110, 132], 0xba9876543210, 338),
  (false, [26, 78, 110, 139], 0xba9876543210, 339),
  (false, [26, 78, 110, 151], 0xba9876543210, 340),
  (false, [26, 78, 110, 152], 0xba9876543210, 341),
  (false, [26, 78, 114, 138], 0xb98a57643120, 327),
  (false, [26, 78, 116, 137], 0xba9876543210, 342),
  (false, [26, 78, 123, 138], 0xb98a57643120, 276),
  (false, [26, 78, 124, 137], 0xb89a56743120, 303),
  (false, [26, 78, 125, 137], 0xba9876543210, 343)
]

private def routeRows600 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 78, 125, 138], 0xba9876543210, 344),
  (false, [26, 78, 137, 144], 0xba9876543210, 345),
  (false, [26, 78, 137, 152], 0xba9876543210, 346),
  (false, [26, 78, 138, 142], 0xba9876543210, 347),
  (false, [26, 78, 138, 151], 0xba9876543210, 348),
  (false, [26, 82, 87, 123], 0xb9a875643120, 262),
  (false, [26, 82, 87, 124], 0xb9a875643120, 261),
  (false, [26, 82, 88, 108], 0xb9a875643120, 324),
  (false, [26, 82, 88, 151], 0xb9a875643120, 326),
  (false, [26, 82, 88, 152], 0xb9a875643120, 325),
  (false, [26, 82, 93, 116], 0xb8a965742130, 263),
  (false, [26, 82, 94, 105], 0xba9876543210, 349),
  (false, [26, 82, 94, 123], 0xb98a57641320, 280),
  (false, [26, 82, 94, 124], 0xb89a56741230, 280),
  (false, [26, 82, 94, 125], 0xba9876543210, 350),
  (false, [26, 82, 94, 129], 0xba9876543210, 351),
  (false, [26, 82, 94, 132], 0xba9876543210, 352),
  (false, [26, 82, 94, 141], 0xb9a875643120, 351),
  (false, [26, 82, 94, 144], 0xb9a875643120, 352),
  (false, [26, 82, 96, 105], 0xb8a965743120, 342),
  (false, [26, 82, 96, 144], 0xb8a965742130, 336),
  (false, [26, 82, 97, 108], 0xba9876543210, 353),
  (false, [26, 82, 97, 113], 0xb98a57641320, 263),
  (false, [26, 82, 97, 116], 0xba9876543210, 354)
]

private def routeRows624 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 82, 97, 125], 0xba9876543210, 355),
  (false, [26, 82, 97, 129], 0xba9876543210, 356),
  (false, [26, 82, 97, 132], 0xba9876543210, 357),
  (false, [26, 82, 97, 151], 0xba9876543210, 358),
  (false, [26, 82, 97, 152], 0xba9876543210, 359),
  (false, [26, 82, 100, 132], 0xba9876543210, 360),
  (false, [26, 82, 105, 116], 0xb98a57641320, 359),
  (false, [26, 82, 105, 123], 0xb98a57641320, 285),
  (false, [26, 82, 105, 124], 0xb89a56741320, 308),
  (false, [26, 82, 105, 127], 0xba9876543210, 361),
  (false, [26, 82, 105, 129], 0xba9876543210, 362),
  (false, [26, 82, 105, 139], 0xba9876543210, 363),
  (false, [26, 82, 105, 151], 0xba9876543210, 364),
  (false, [26, 82, 105, 152], 0xba9876543210, 365),
  (false, [26, 82, 106, 132], 0xba9876543210, 366),
  (false, [26, 82, 108, 116], 0xb98a57641320, 358),
  (false, [26, 82, 108, 123], 0xb98a57641320, 284),
  (false, [26, 82, 108, 124], 0xb89a56741320, 307),
  (false, [26, 82, 108, 127], 0xba9876543210, 367),
  (false, [26, 82, 108, 129], 0xba9876543210, 368),
  (false, [26, 82, 108, 139], 0xba9876543210, 369),
  (false, [26, 82, 108, 141], 0xba9876543210, 370),
  (false, [26, 82, 108, 144], 0xba9876543210, 371),
  (false, [26, 82, 114, 129], 0xb98a57643120, 328)
]

private def routeRows648 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 82, 114, 144], 0xb98a57643120, 330),
  (false, [26, 82, 114, 152], 0xb98a57643120, 329),
  (false, [26, 82, 116, 132], 0xb98a57643120, 353),
  (false, [26, 82, 116, 139], 0xb98a57643120, 355),
  (false, [26, 82, 116, 142], 0xb98a57643120, 356),
  (false, [26, 82, 116, 151], 0xb98a57643120, 357),
  (false, [26, 82, 123, 129], 0xb98a57643120, 279),
  (false, [26, 82, 123, 131], 0xb98a57643120, 278),
  (false, [26, 82, 123, 139], 0xb98a57643120, 281),
  (false, [26, 82, 123, 144], 0xb98a57643120, 283),
  (false, [26, 82, 123, 152], 0xb98a57643120, 282),
  (false, [26, 82, 124, 132], 0xb89a56743120, 305),
  (false, [26, 82, 124, 139], 0xb89a56743120, 306),
  (false, [26, 82, 124, 142], 0xb89a56742130, 288),
  (false, [26, 82, 124, 151], 0xb89a56742130, 296),
  (false, [26, 82, 125, 129], 0xba9876543210, 372),
  (false, [26, 82, 125, 132], 0xba9876543210, 373),
  (false, [26, 82, 125, 139], 0xba9876543210, 374),
  (false, [26, 82, 125, 144], 0xba9876543210, 375),
  (false, [26, 82, 125, 151], 0xba9876543210, 376),
  (false, [26, 82, 125, 152], 0xba9876543210, 377),
  (false, [26, 82, 129, 142], 0xba9876543210, 378),
  (false, [26, 82, 129, 151], 0xba9876543210, 379),
  (false, [26, 82, 131, 151], 0xba9876543210, 380)
]

private def routeRows672 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 82, 132, 144], 0xba9876543210, 381),
  (false, [26, 82, 132, 152], 0xba9876543210, 382),
  (false, [26, 82, 139, 144], 0xba9876543210, 383),
  (false, [26, 82, 139, 151], 0xba9876543210, 384),
  (false, [26, 82, 139, 152], 0xba9876543210, 385),
  (false, [26, 105, 114, 138], 0xb98a57642130, 341),
  (false, [26, 105, 114, 152], 0xb98a57642130, 346),
  (false, [26, 105, 116, 137], 0xb98a57642130, 365),
  (false, [26, 105, 116, 139], 0xb98a57642130, 377),
  (false, [26, 105, 116, 151], 0xb98a57642130, 382),
  (false, [26, 105, 116, 153], 0xb98a57642130, 385),
  (false, [26, 105, 123, 138], 0xb98a57642130, 302),
  (false, [26, 105, 123, 139], 0xb98a57642130, 316),
  (false, [26, 105, 123, 152], 0xb98a57642130, 318),
  (false, [26, 105, 123, 153], 0xb98a57642130, 323),
  (false, [26, 105, 137, 152], 0xba9876543210, 386),
  (false, [26, 105, 137, 153], 0xba9876543210, 387),
  (false, [26, 105, 138, 151], 0xba9876543210, 388),
  (false, [26, 105, 138, 153], 0xba9876543210, 389),
  (false, [26, 105, 139, 151], 0xb9a875642310, 389),
  (false, [26, 105, 139, 152], 0xb9a875642310, 387),
  (false, [26, 105, 139, 153], 0xba9876543210, 390),
  (false, [26, 106, 116, 132], 0xb98a57642130, 370),
  (false, [26, 106, 117, 132], 0xb89a56742130, 347)
]

private def routeRows696 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 106, 118, 131], 0xb89a56742130, 378),
  (false, [26, 106, 123, 131], 0xb98a57642130, 293),
  (false, [26, 106, 124, 132], 0xb89a56742130, 319),
  (false, [26, 106, 131, 141], 0xba9876543210, 391),
  (false, [26, 106, 132, 144], 0xba9876543210, 392),
  (false, [26, 106, 132, 153], 0xba9876543210, 393),
  (false, [26, 108, 114, 138], 0xb98a57642130, 340),
  (false, [26, 108, 114, 144], 0xb98a57642130, 348),
  (false, [26, 108, 116, 137], 0xb98a57642130, 364),
  (false, [26, 108, 116, 139], 0xb98a57642130, 376),
  (false, [26, 108, 116, 141], 0xb98a57642130, 380),
  (false, [26, 108, 116, 142], 0xb98a57642130, 379),
  (false, [26, 108, 116, 153], 0xb98a57642130, 384),
  (false, [26, 108, 117, 137], 0xb89a56742130, 345),
  (false, [26, 108, 117, 141], 0xb89a56742130, 335),
  (false, [26, 108, 118, 138], 0xb89a56742130, 381),
  (false, [26, 108, 118, 139], 0xb89a56742130, 383),
  (false, [26, 108, 118, 144], 0xb89a56742130, 371),
  (false, [26, 108, 118, 153], 0xb89a56742130, 375),
  (false, [26, 108, 123, 138], 0xb98a57642130, 301),
  (false, [26, 108, 123, 139], 0xb98a57642130, 315),
  (false, [26, 108, 123, 144], 0xb98a57642130, 320),
  (false, [26, 108, 123, 153], 0xb98a57642130, 322),
  (false, [26, 108, 124, 137], 0xb89a56742130, 317)
]

private def routeRows720 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 108, 124, 139], 0xb89a56742130, 321),
  (false, [26, 108, 124, 141], 0xb89a56742130, 295),
  (false, [26, 108, 124, 142], 0xb89a56742130, 294),
  (false, [26, 108, 124, 153], 0xb89a56742130, 314),
  (false, [26, 108, 137, 144], 0xba8967543120, 388),
  (false, [26, 108, 137, 153], 0xba8967543120, 389),
  (false, [26, 108, 138, 141], 0xb8a965741320, 392),
  (false, [26, 108, 138, 142], 0xb89a56741230, 392),
  (false, [26, 108, 138, 153], 0xba9876543210, 394),
  (false, [26, 108, 139, 141], 0xb8a965741320, 393),
  (false, [26, 108, 139, 144], 0xba9876543210, 395),
  (false, [26, 108, 139, 153], 0xba9876543210, 396),
  (false, [26, 125, 131, 151], 0xb98a57642130, 393),
  (false, [26, 125, 132, 144], 0xb98a57642130, 394),
  (false, [26, 125, 132, 152], 0xb89a56741230, 389),
  (false, [26, 125, 132, 153], 0xb98a57642130, 396),
  (false, [26, 125, 137, 144], 0xb98a57642130, 389),
  (false, [26, 125, 137, 152], 0xb98a57642130, 387),
  (false, [26, 125, 137, 153], 0xba8967543120, 390),
  (false, [26, 125, 138, 142], 0xb89a56741230, 393),
  (false, [26, 125, 138, 151], 0xba8967543120, 395),
  (false, [26, 125, 138, 153], 0xba8967543120, 396),
  (false, [26, 125, 139, 144], 0xb89a56741230, 396),
  (false, [26, 125, 139, 151], 0xb8a965741320, 396)
]

private def routeRows744 : List (Bool × List Nat × Nat × Nat) := [
  (false, [26, 125, 139, 152], 0xb8a965741320, 390),
  (false, [26, 125, 139, 153], 0xba9876543210, 397),
  (false, [74, 92, 108, 123], 0xba9876543210, 398),
  (false, [74, 92, 108, 124], 0xba9876543210, 399),
  (false, [74, 92, 111, 123], 0xba9876543210, 400),
  (false, [74, 92, 111, 124], 0xba9876543210, 401),
  (false, [74, 92, 123, 135], 0xba8967542130, 400),
  (false, [74, 92, 123, 138], 0xba8967542130, 398),
  (false, [74, 92, 123, 149], 0xba9876543210, 402),
  (false, [74, 92, 123, 152], 0xba9876543210, 403),
  (false, [74, 92, 124, 132], 0xba9876543210, 404),
  (false, [74, 92, 124, 135], 0xba9876543210, 405),
  (false, [74, 92, 124, 137], 0xba9876543210, 406),
  (false, [74, 92, 124, 146], 0xba9876543210, 407),
  (false, [74, 92, 124, 149], 0xba9876543210, 408),
  (false, [74, 92, 124, 151], 0xba9876543210, 409),
  (false, [74, 95, 105, 123], 0xba8967541320, 406),
  (false, [74, 95, 105, 124], 0xba9876543210, 410),
  (false, [74, 95, 110, 123], 0xba8967541320, 404),
  (false, [74, 95, 110, 124], 0xba9876543210, 411),
  (false, [74, 95, 111, 123], 0xba8967541320, 405),
  (false, [74, 95, 111, 124], 0xba9876543210, 412),
  (false, [74, 95, 123, 135], 0xba8967542130, 401),
  (false, [74, 95, 123, 138], 0xba8967542130, 399)
]

private def routeRows768 : List (Bool × List Nat × Nat × Nat) := [
  (false, [74, 95, 123, 144], 0xba8967543120, 409),
  (false, [74, 95, 123, 148], 0xba8967543120, 407),
  (false, [74, 95, 123, 149], 0xba8967543120, 408),
  (false, [74, 95, 124, 132], 0xba8967542130, 411),
  (false, [74, 95, 124, 135], 0xba8967542130, 412),
  (false, [74, 95, 124, 137], 0xba8967542130, 410),
  (false, [74, 95, 124, 146], 0xba9876543210, 413),
  (false, [74, 95, 124, 148], 0xba8967543120, 413),
  (false, [74, 95, 124, 149], 0xba9876543210, 414),
  (false, [77, 89, 107, 123], 0xb9a875643201, 401),
  (false, [77, 89, 107, 124], 0xb9a875643201, 400),
  (false, [77, 89, 110, 123], 0xb9a875643201, 399),
  (false, [77, 89, 110, 124], 0xb9a875643201, 398),
  (false, [77, 89, 123, 130], 0xb9a875643201, 407),
  (false, [77, 89, 123, 134], 0xb9a875643201, 408),
  (false, [77, 89, 123, 138], 0xb9a875643201, 409),
  (false, [77, 89, 123, 144], 0xb9a875643201, 404),
  (false, [77, 89, 123, 148], 0xb9a875643201, 405),
  (false, [77, 89, 123, 152], 0xb9a875643201, 406),
  (false, [77, 89, 124, 134], 0xb9a875643201, 402),
  (false, [77, 89, 124, 137], 0xb9a875643201, 403),
  (false, [77, 89, 124, 148], 0xb8a965742103, 400),
  (false, [77, 89, 124, 151], 0xb8a965742103, 398),
  (false, [77, 91, 107, 144], 0xa8b975641203, 404)
]

private def routeRows792 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 91, 107, 148], 0xa9b865743102, 411),
  (false, [77, 91, 110, 151], 0xa9b875643102, 410),
  (false, [77, 91, 110, 152], 0xa8b965741203, 406),
  (false, [77, 92, 103, 119], 0xb98a57640321, 414),
  (false, [77, 92, 103, 123], 0xba9876543210, 415),
  (false, [77, 92, 103, 124], 0xb9a875643201, 415),
  (false, [77, 92, 103, 133], 0x8b9a57640132, 414),
  (false, [77, 92, 103, 137], 0x9ba876543021, 415),
  (false, [77, 92, 103, 138], 0xab9875643120, 415),
  (false, [77, 92, 103, 147], 0x98ba57640213, 414),
  (false, [77, 92, 103, 151], 0xa9b876543102, 415),
  (false, [77, 92, 103, 152], 0x9ab875643012, 415),
  (false, [77, 92, 106, 130], 0x9ba856743021, 412),
  (false, [77, 92, 106, 134], 0x8ba957641032, 405),
  (false, [77, 92, 107, 119], 0xb98a57640321, 413),
  (false, [77, 92, 107, 123], 0xba9876543210, 416),
  (false, [77, 92, 107, 124], 0xba9876543210, 417),
  (false, [77, 92, 107, 133], 0x8b9a57640132, 408),
  (false, [77, 92, 107, 137], 0xba9876543210, 418),
  (false, [77, 92, 107, 138], 0xba9876543210, 419),
  (false, [77, 92, 107, 143], 0x98ba75640213, 407),
  (false, [77, 92, 107, 146], 0xba9876543210, 420),
  (false, [77, 92, 107, 149], 0xba9876543210, 421),
  (false, [77, 92, 109, 146], 0x9ab857643012, 412)
]

private def routeRows816 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 92, 109, 149], 0x8ab956741023, 405),
  (false, [77, 92, 111, 119], 0xb89a56740312, 413),
  (false, [77, 92, 111, 123], 0xb9a875643201, 417),
  (false, [77, 92, 111, 124], 0xb9a875643201, 416),
  (false, [77, 92, 111, 127], 0x9b8a76540231, 407),
  (false, [77, 92, 111, 130], 0xb9a875643201, 420),
  (false, [77, 92, 111, 134], 0xb9a875643201, 421),
  (false, [77, 92, 111, 147], 0x89ba56740123, 408),
  (false, [77, 92, 111, 151], 0xb9a875643201, 419),
  (false, [77, 92, 111, 152], 0xb9a875643201, 418),
  (false, [77, 92, 119, 130], 0xb98a57642031, 412),
  (false, [77, 92, 119, 137], 0xb98a57642031, 410),
  (false, [77, 92, 119, 138], 0xb98a57642031, 411),
  (false, [77, 92, 119, 146], 0xb89a56742013, 412),
  (false, [77, 92, 119, 151], 0xb89a56742013, 411),
  (false, [77, 92, 119, 152], 0xb89a56742013, 410),
  (false, [77, 92, 123, 130], 0x9b8a76540231, 420),
  (false, [77, 92, 123, 134], 0xa98b67541032, 418),
  (false, [77, 92, 123, 138], 0xba9876543210, 422),
  (false, [77, 92, 123, 149], 0xba9876543210, 423),
  (false, [77, 92, 123, 152], 0xba9876543210, 424),
  (false, [77, 92, 124, 134], 0xb9a875643201, 423),
  (false, [77, 92, 124, 137], 0xb9a875643201, 424),
  (false, [77, 92, 124, 146], 0x98ba75640213, 420)
]

private def routeRows840 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 92, 124, 149], 0xa89b65741023, 418),
  (false, [77, 92, 124, 151], 0xb9a875643201, 422),
  (false, [77, 92, 125, 130], 0xba9876543210, 425),
  (false, [77, 92, 125, 134], 0xba9876543210, 426),
  (false, [77, 92, 125, 137], 0xba9876543210, 427),
  (false, [77, 92, 125, 138], 0xba9876543210, 428),
  (false, [77, 92, 125, 146], 0xa8b976541203, 425),
  (false, [77, 92, 125, 149], 0xb9a875643201, 426),
  (false, [77, 92, 125, 151], 0xb9a875643201, 428),
  (false, [77, 92, 125, 152], 0xb9a875643201, 427),
  (false, [77, 92, 130, 146], 0xba9876543210, 429),
  (false, [77, 92, 130, 149], 0xba9876543210, 430),
  (false, [77, 92, 130, 151], 0xab8975643120, 430),
  (false, [77, 92, 134, 146], 0xb9a875642301, 430),
  (false, [77, 92, 134, 151], 0xba9876543210, 431),
  (false, [77, 92, 134, 152], 0xba9876543210, 432),
  (false, [77, 92, 137, 149], 0xb9a875642301, 432),
  (false, [77, 92, 137, 152], 0xba9876543210, 433),
  (false, [77, 92, 138, 146], 0xa8b976541302, 430),
  (false, [77, 92, 138, 149], 0xb9a875642301, 431),
  (false, [77, 92, 138, 151], 0xba9876543210, 434),
  (false, [77, 93, 103, 118], 0xb9a857643201, 412),
  (false, [77, 93, 103, 121], 0xb8a956741302, 405),
  (false, [77, 93, 110, 118], 0xb9a857643201, 410)
]

private def routeRows864 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 93, 110, 121], 0xb8a956741302, 406),
  (false, [77, 93, 111, 118], 0xb9a857643201, 411),
  (false, [77, 93, 111, 121], 0xb8a956741302, 404),
  (false, [77, 93, 118, 130], 0xb9a857643201, 414),
  (false, [77, 93, 118, 134], 0xb9a857643201, 413),
  (false, [77, 93, 118, 138], 0xb8a956743102, 413),
  (false, [77, 93, 118, 144], 0xb8a956742103, 412),
  (false, [77, 93, 118, 148], 0xb8a956742103, 411),
  (false, [77, 93, 118, 149], 0xb8a956742103, 410),
  (false, [77, 93, 121, 130], 0xb8a956743102, 408),
  (false, [77, 93, 121, 137], 0xb8a956743102, 409),
  (false, [77, 93, 121, 138], 0xb8a956743102, 407),
  (false, [77, 93, 121, 144], 0xb8a956742103, 401),
  (false, [77, 93, 121, 146], 0xb8a956742103, 399),
  (false, [77, 95, 100, 137], 0x9ba876543021, 400),
  (false, [77, 95, 100, 138], 0x9ba876543021, 401),
  (false, [77, 95, 101, 146], 0x8ab976541023, 404),
  (false, [77, 95, 101, 149], 0x9ab867543012, 411),
  (false, [77, 95, 103, 119], 0xb89a56740312, 408),
  (false, [77, 95, 103, 123], 0xab9875643120, 419),
  (false, [77, 95, 103, 124], 0xab9875643120, 418),
  (false, [77, 95, 103, 133], 0x9b8a56740231, 413),
  (false, [77, 95, 103, 137], 0xab9875643120, 417),
  (false, [77, 95, 103, 138], 0xab9875643120, 416)
]

private def routeRows888 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 95, 103, 141], 0x89ba76540123, 407),
  (false, [77, 95, 103, 144], 0xab9875643120, 420),
  (false, [77, 95, 103, 148], 0xab9875643120, 421),
  (false, [77, 95, 110, 119], 0xb89a56740312, 409),
  (false, [77, 95, 110, 123], 0xba9876543210, 435),
  (false, [77, 95, 110, 124], 0xb8a965741302, 422),
  (false, [77, 95, 110, 127], 0x9b8a76540231, 402),
  (false, [77, 95, 110, 130], 0x9b8a76540231, 423),
  (false, [77, 95, 110, 134], 0x8b9a67540132, 423),
  (false, [77, 95, 110, 143], 0x98ba65740213, 409),
  (false, [77, 95, 110, 146], 0x9ab867543012, 435),
  (false, [77, 95, 110, 149], 0xa8b956741203, 422),
  (false, [77, 95, 111, 119], 0xb89a56740312, 407),
  (false, [77, 95, 111, 123], 0x9ab865743012, 421),
  (false, [77, 95, 111, 124], 0x9ab865743012, 420),
  (false, [77, 95, 111, 127], 0x9b8a76540231, 408),
  (false, [77, 95, 111, 130], 0x9ab865743012, 418),
  (false, [77, 95, 111, 134], 0x9ab865743012, 419),
  (false, [77, 95, 111, 141], 0x89ba76540123, 413),
  (false, [77, 95, 111, 144], 0x9ab865743012, 416),
  (false, [77, 95, 111, 148], 0x9ab865743012, 417),
  (false, [77, 95, 119, 130], 0xb89a56743012, 405),
  (false, [77, 95, 119, 137], 0xb89a56743012, 406),
  (false, [77, 95, 119, 138], 0xb89a56743012, 404)
]

private def routeRows912 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 95, 119, 144], 0xb89a56742013, 399),
  (false, [77, 95, 119, 146], 0xb89a56742013, 401),
  (false, [77, 95, 123, 130], 0x9b8a76540231, 421),
  (false, [77, 95, 123, 134], 0xa98b67541032, 419),
  (false, [77, 95, 123, 138], 0xb98a57642031, 435),
  (false, [77, 95, 123, 144], 0xb8a965742103, 435),
  (false, [77, 95, 123, 148], 0x98ab57640123, 421),
  (false, [77, 95, 123, 149], 0xa8b956741203, 419),
  (false, [77, 95, 124, 134], 0xb8a965743102, 423),
  (false, [77, 95, 124, 137], 0xb8a965743102, 424),
  (false, [77, 95, 124, 146], 0xb8a965742103, 416),
  (false, [77, 95, 124, 148], 0xb89a56742013, 417),
  (false, [77, 95, 124, 149], 0xb8a965742103, 415),
  (false, [77, 95, 125, 130], 0xab8975641230, 426),
  (false, [77, 95, 125, 134], 0xba9876543210, 436),
  (false, [77, 95, 125, 137], 0xba9876543210, 437),
  (false, [77, 95, 125, 138], 0xba9876543210, 438),
  (false, [77, 95, 125, 144], 0xba9876543210, 439),
  (false, [77, 95, 125, 146], 0xa8b956741203, 438),
  (false, [77, 95, 125, 148], 0xba9876543210, 440),
  (false, [77, 95, 125, 149], 0xa8b956741203, 428),
  (false, [77, 95, 130, 146], 0x9b8a76542031, 430),
  (false, [77, 95, 130, 148], 0xab8975643120, 432),
  (false, [77, 95, 130, 149], 0xab8975643120, 431)
]

private def routeRows936 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 95, 134, 144], 0xba9876543210, 441),
  (false, [77, 95, 134, 146], 0xba9876543210, 442),
  (false, [77, 95, 137, 144], 0xba9876543210, 443),
  (false, [77, 95, 137, 148], 0x89ab57640123, 432),
  (false, [77, 95, 137, 149], 0x98ba65740213, 434),
  (false, [77, 95, 138, 146], 0xba9876543210, 444),
  (false, [77, 95, 138, 148], 0x8a9b65741032, 442),
  (false, [77, 95, 138, 149], 0x89ab56740123, 430),
  (false, [77, 96, 103, 144], 0xa9b856743102, 412),
  (false, [77, 96, 103, 148], 0xa8b957641203, 405),
  (false, [77, 96, 110, 146], 0xa9b857643102, 399),
  (false, [77, 96, 110, 149], 0xa9b857643102, 398),
  (false, [77, 96, 111, 144], 0xa9b856743102, 401),
  (false, [77, 96, 111, 148], 0xa9b856743102, 400),
  (false, [77, 97, 103, 115], 0xb98a75640321, 407),
  (false, [77, 97, 103, 118], 0x9ba876543021, 420),
  (false, [77, 97, 103, 121], 0x9ba876543021, 421),
  (false, [77, 97, 103, 133], 0x8b9a57640132, 413),
  (false, [77, 97, 103, 137], 0x9ba876543021, 416),
  (false, [77, 97, 103, 138], 0x9ba876543021, 417),
  (false, [77, 97, 103, 147], 0x98ba57640213, 408),
  (false, [77, 97, 103, 151], 0x9ba876543021, 418),
  (false, [77, 97, 103, 152], 0x9ba876543021, 419),
  (false, [77, 97, 106, 130], 0x9ba856743021, 411)
]

private def routeRows960 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 97, 106, 134], 0x8ba957641032, 404),
  (false, [77, 97, 107, 115], 0xb98a75640321, 408),
  (false, [77, 97, 107, 118], 0xa9b867543102, 418),
  (false, [77, 97, 107, 121], 0xa9b867543102, 419),
  (false, [77, 97, 107, 133], 0x8b9a57640132, 407),
  (false, [77, 97, 107, 137], 0xa9b867543102, 420),
  (false, [77, 97, 107, 138], 0xa9b867543102, 421),
  (false, [77, 97, 107, 143], 0x98ba75640213, 413),
  (false, [77, 97, 107, 146], 0xa9b867543102, 416),
  (false, [77, 97, 107, 149], 0xa9b867543102, 417),
  (false, [77, 97, 109, 146], 0x9ab857643012, 401),
  (false, [77, 97, 109, 149], 0x9ab857643012, 400),
  (false, [77, 97, 111, 115], 0xb98a75640321, 409),
  (false, [77, 97, 111, 118], 0xba8976541320, 422),
  (false, [77, 97, 111, 121], 0xb9a857643201, 435),
  (false, [77, 97, 111, 127], 0x9b8a76540231, 409),
  (false, [77, 97, 111, 130], 0xab8975641230, 422),
  (false, [77, 97, 111, 134], 0x9ba856743021, 435),
  (false, [77, 97, 111, 147], 0x98ba57640213, 402),
  (false, [77, 97, 111, 151], 0x98ba57640213, 423),
  (false, [77, 97, 111, 152], 0x89ba56740123, 423),
  (false, [77, 97, 115, 134], 0xb98a75642031, 401),
  (false, [77, 97, 115, 137], 0xb98a75642031, 399),
  (false, [77, 97, 115, 146], 0xb98a75643021, 404)
]

private def routeRows984 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 97, 115, 149], 0xb98a75643021, 406),
  (false, [77, 97, 115, 151], 0xb98a75643021, 405),
  (false, [77, 97, 118, 130], 0xba8976542130, 415),
  (false, [77, 97, 118, 134], 0xba8976542130, 416),
  (false, [77, 97, 118, 138], 0xb98a75642031, 417),
  (false, [77, 97, 118, 149], 0xba8976543120, 424),
  (false, [77, 97, 118, 152], 0xba8976543120, 423),
  (false, [77, 97, 121, 130], 0xab8975641230, 419),
  (false, [77, 97, 121, 137], 0xba8976542130, 435),
  (false, [77, 97, 121, 138], 0x9a8b65740132, 421),
  (false, [77, 97, 121, 146], 0xb89a65742013, 435),
  (false, [77, 97, 121, 151], 0x98ba57640213, 421),
  (false, [77, 97, 121, 152], 0xa89b56741023, 419),
  (false, [77, 97, 125, 130], 0xab8975641230, 428),
  (false, [77, 97, 125, 134], 0xab8975641230, 438),
  (false, [77, 97, 125, 137], 0xb9a857643201, 439),
  (false, [77, 97, 125, 138], 0xb9a857643201, 440),
  (false, [77, 97, 125, 146], 0xb9a857643201, 438),
  (false, [77, 97, 125, 149], 0xb9a857643201, 437),
  (false, [77, 97, 125, 151], 0xa8b967541203, 426),
  (false, [77, 97, 125, 152], 0xa8b967541203, 436),
  (false, [77, 97, 130, 146], 0x8a9b75641032, 430),
  (false, [77, 97, 130, 149], 0x9b8a76542031, 434),
  (false, [77, 97, 130, 151], 0x9b8a76542031, 431)
]

private def routeRows1008 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 97, 134, 146], 0xab8975643120, 444),
  (false, [77, 97, 134, 151], 0x98ba57640213, 430),
  (false, [77, 97, 134, 152], 0xa8b967541302, 442),
  (false, [77, 97, 137, 149], 0x8a9b67541032, 443),
  (false, [77, 97, 137, 152], 0xa8b967541302, 441),
  (false, [77, 97, 138, 146], 0x89ab76540123, 442),
  (false, [77, 97, 138, 149], 0x8a9b65741032, 432),
  (false, [77, 97, 138, 151], 0xa8b967541302, 432),
  (false, [77, 98, 100, 137], 0x9ba876543021, 398),
  (false, [77, 98, 100, 138], 0x9ba876543021, 399),
  (false, [77, 98, 101, 151], 0x8ab967541023, 406),
  (false, [77, 98, 101, 152], 0x9ab876543012, 410),
  (false, [77, 98, 106, 130], 0x9ba856743021, 410),
  (false, [77, 98, 106, 134], 0x8ba957641032, 406),
  (false, [77, 98, 107, 115], 0xb98a75640321, 402),
  (false, [77, 98, 107, 118], 0xb98a75640321, 423),
  (false, [77, 98, 107, 121], 0xb89a65740312, 423),
  (false, [77, 98, 107, 133], 0x8b9a57640132, 409),
  (false, [77, 98, 107, 137], 0x8ba967541032, 422),
  (false, [77, 98, 107, 138], 0xab9875643120, 435),
  (false, [77, 98, 107, 141], 0x89ba67540123, 409),
  (false, [77, 98, 107, 144], 0xa9b865743102, 435),
  (false, [77, 98, 107, 148], 0x8ab957641023, 422),
  (false, [77, 98, 109, 144], 0x9ab856743012, 399)
]

private def routeRows1032 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 98, 109, 148], 0x9ab856743012, 398),
  (false, [77, 98, 110, 115], 0xb98a75640321, 403),
  (false, [77, 98, 110, 118], 0xb98a75640321, 424),
  (false, [77, 98, 110, 121], 0xb89a65740312, 424),
  (false, [77, 98, 110, 127], 0x9b8a76540231, 403),
  (false, [77, 98, 110, 130], 0x9b8a76540231, 424),
  (false, [77, 98, 110, 134], 0x8b9a67540132, 424),
  (false, [77, 98, 110, 147], 0x89ba57640123, 403),
  (false, [77, 98, 110, 151], 0x89ba57640123, 424),
  (false, [77, 98, 110, 152], 0x98ba56740213, 424),
  (false, [77, 98, 115, 134], 0xb98a75642031, 400),
  (false, [77, 98, 115, 137], 0xb98a75642031, 398),
  (false, [77, 98, 115, 148], 0xb89a65742013, 398),
  (false, [77, 98, 115, 151], 0xb89a65742013, 400),
  (false, [77, 98, 118, 130], 0xb98a75642031, 415),
  (false, [77, 98, 118, 134], 0xba8976542130, 417),
  (false, [77, 98, 118, 138], 0xb98a75642031, 416),
  (false, [77, 98, 118, 144], 0x98ab75640123, 420),
  (false, [77, 98, 118, 148], 0xb98a75643021, 422),
  (false, [77, 98, 118, 152], 0xa8b965741203, 418),
  (false, [77, 98, 121, 130], 0xab8975641230, 418),
  (false, [77, 98, 121, 137], 0xb89a65743012, 422),
  (false, [77, 98, 121, 138], 0x9a8b65740132, 420),
  (false, [77, 98, 121, 144], 0xb89a65742013, 416)
]

private def routeRows1056 : List (Bool × List Nat × Nat × Nat) := [
  (false, [77, 98, 121, 151], 0xb8a956742103, 417),
  (false, [77, 98, 121, 152], 0xb89a65742013, 415),
  (false, [77, 98, 125, 130], 0xab8975641230, 427),
  (false, [77, 98, 125, 134], 0xab8975641230, 437),
  (false, [77, 98, 125, 137], 0xba9876543210, 445),
  (false, [77, 98, 125, 138], 0x9b8a56740231, 439),
  (false, [77, 98, 125, 144], 0x98ba76540213, 439),
  (false, [77, 98, 125, 148], 0xa8b965741203, 445),
  (false, [77, 98, 125, 151], 0xa8b965741203, 437),
  (false, [77, 98, 125, 152], 0xa8b965741203, 427),
  (false, [77, 98, 130, 148], 0x9b8a76542031, 433),
  (false, [77, 98, 130, 151], 0x9b8a76542031, 432),
  (false, [77, 98, 134, 144], 0x98ba76540213, 443),
  (false, [77, 98, 134, 151], 0x89ab67540123, 434),
  (false, [77, 98, 134, 152], 0x98ba56740213, 432),
  (false, [77, 98, 137, 144], 0x98ba76540213, 441),
  (false, [77, 98, 137, 148], 0x8a9b67541032, 433),
  (false, [77, 98, 137, 152], 0xa8b965741302, 433),
  (false, [77, 98, 138, 148], 0x8a9b65741032, 441),
  (false, [77, 98, 138, 151], 0xa8b965741302, 443),
  (false, [77, 125, 139, 144], 0xba9876543210, 446),
  (false, [77, 125, 139, 146], 0xba8976543120, 446),
  (false, [77, 125, 139, 148], 0xba9876543210, 447),
  (false, [77, 125, 139, 149], 0xab9875643120, 447)
]

private def routeRows1080 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 0, 0, 0], 0xba9876543210, 448),
  (true, [73, 144, 0, 0], 0xba9876543210, 449),
  (true, [125, 26, 0, 0], 0xba9876543210, 450),
  (true, [125, 77, 0, 0], 0xba9876543210, 451),
  (true, [125, 139, 0, 0], 0xba9876543210, 452),
  (true, [73, 26, 144, 0], 0xba9876543210, 453),
  (true, [73, 26, 152, 0], 0xba9876543210, 454),
  (true, [73, 30, 144, 0], 0xba9876543210, 455),
  (true, [73, 30, 151, 0], 0xba9876543210, 456),
  (true, [73, 90, 144, 0], 0xba9876543210, 457),
  (true, [73, 90, 148, 0], 0xba9876543210, 458),
  (true, [73, 90, 151, 0], 0xba9876543210, 459),
  (true, [73, 90, 152, 0], 0xba9876543210, 460),
  (true, [73, 125, 144, 0], 0xba9876543210, 461),
  (true, [125, 26, 40, 0], 0xba9876543210, 462),
  (true, [125, 26, 42, 0], 0xba9876543210, 463),
  (true, [125, 26, 43, 0], 0xba9876543210, 464),
  (true, [125, 26, 45, 0], 0xba9876543210, 465),
  (true, [125, 26, 65, 0], 0xba9876543210, 466),
  (true, [125, 26, 72, 0], 0xba9876543210, 467),
  (true, [125, 26, 77, 0], 0xba9876543210, 468),
  (true, [125, 26, 81, 0], 0xba9876543210, 469),
  (true, [125, 26, 82, 0], 0xba9876543210, 470),
  (true, [125, 26, 85, 0], 0xba9876543210, 471)
]

private def routeRows1104 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 132, 0], 0xba9876543210, 472),
  (true, [125, 26, 137, 0], 0xba9876543210, 473),
  (true, [125, 26, 138, 0], 0xba9876543210, 474),
  (true, [125, 26, 139, 0], 0xba9876543210, 475),
  (true, [125, 77, 92, 0], 0xba9876543210, 476),
  (true, [125, 77, 95, 0], 0xba9876543210, 477),
  (true, [125, 77, 97, 0], 0xb9a857643120, 477),
  (true, [125, 77, 98, 0], 0xba9876543210, 478),
  (true, [125, 77, 139, 0], 0xba9876543210, 479),
  (true, [125, 77, 144, 0], 0xba9876543210, 480),
  (true, [125, 77, 146, 0], 0xba9876543210, 481),
  (true, [125, 77, 148, 0], 0xba9876543210, 482),
  (true, [125, 77, 149, 0], 0xba9876543210, 483),
  (true, [125, 139, 153, 0], 0xba9876543210, 484),
  (true, [0, 125, 139, 153], 0xba9876543210, 485),
  (true, [73, 16, 26, 151], 0xba9876543210, 486),
  (true, [73, 16, 26, 152], 0xba9876543210, 487),
  (true, [73, 16, 33, 151], 0xba9876543210, 488),
  (true, [73, 16, 95, 148], 0xba9876543210, 489),
  (true, [73, 16, 95, 149], 0xba9876543210, 490),
  (true, [73, 26, 40, 141], 0xba9876543210, 491),
  (true, [73, 26, 42, 144], 0xba9876543210, 492),
  (true, [73, 26, 43, 141], 0xba9876543210, 493),
  (true, [73, 26, 43, 144], 0xba9876543210, 494)
]

private def routeRows1128 : List (Bool × List Nat × Nat × Nat) := [
  (true, [73, 26, 45, 144], 0xba9876543210, 495),
  (true, [73, 26, 58, 144], 0xba9876543210, 496),
  (true, [73, 26, 58, 152], 0xba9876543210, 497),
  (true, [73, 26, 59, 151], 0xba9876543210, 498),
  (true, [73, 26, 59, 152], 0xba9876543210, 499),
  (true, [73, 26, 88, 151], 0xba9876543210, 500),
  (true, [73, 26, 88, 152], 0xba9876543210, 501),
  (true, [73, 26, 92, 151], 0xba9876543210, 502),
  (true, [73, 26, 92, 152], 0xba9876543210, 503),
  (true, [73, 26, 94, 141], 0xba9876543210, 504),
  (true, [73, 26, 94, 144], 0xba9876543210, 505),
  (true, [73, 26, 95, 141], 0xba9876543210, 506),
  (true, [73, 26, 95, 144], 0xba9876543210, 507),
  (true, [73, 26, 96, 144], 0xba9876543210, 508),
  (true, [73, 26, 97, 151], 0xba9876543210, 509),
  (true, [73, 26, 97, 152], 0xba9876543210, 510),
  (true, [73, 26, 105, 151], 0xba9876543210, 511),
  (true, [73, 26, 105, 152], 0xba9876543210, 512),
  (true, [73, 26, 108, 141], 0xba9876543210, 513),
  (true, [73, 26, 108, 144], 0xba9876543210, 514),
  (true, [73, 26, 109, 144], 0xba9876543210, 515),
  (true, [73, 26, 110, 151], 0xba9876543210, 516),
  (true, [73, 26, 110, 152], 0xba9876543210, 517),
  (true, [73, 26, 125, 144], 0xba9876543210, 518)
]

private def routeRows1152 : List (Bool × List Nat × Nat × Nat) := [
  (true, [73, 26, 125, 151], 0xba9876543210, 519),
  (true, [73, 26, 125, 152], 0xba9876543210, 520),
  (true, [73, 30, 39, 142], 0xba8976543120, 493),
  (true, [73, 30, 39, 146], 0xba8976543120, 494),
  (true, [73, 30, 46, 144], 0xba9876543210, 521),
  (true, [73, 30, 52, 146], 0xba9857643120, 497),
  (true, [73, 30, 52, 151], 0xba9857643120, 496),
  (true, [73, 30, 55, 144], 0xba8957643120, 499),
  (true, [73, 30, 55, 152], 0xba8957643120, 498),
  (true, [73, 30, 58, 144], 0xba9876543210, 522),
  (true, [73, 30, 58, 145], 0xba9876543210, 523),
  (true, [73, 30, 58, 152], 0xab9856743120, 522),
  (true, [73, 30, 59, 146], 0xba9876543210, 524),
  (true, [73, 30, 59, 151], 0xba9876543210, 525),
  (true, [73, 30, 59, 152], 0xab8956743120, 524),
  (true, [73, 30, 92, 146], 0xba9876543210, 526),
  (true, [73, 30, 92, 151], 0xba9876543210, 527),
  (true, [73, 30, 92, 152], 0xba9876543210, 528),
  (true, [73, 30, 95, 144], 0xba9876543210, 529),
  (true, [73, 30, 95, 146], 0xba9876543210, 530),
  (true, [73, 30, 97, 146], 0xba9876543210, 531),
  (true, [73, 30, 97, 151], 0xba9876543210, 532),
  (true, [73, 30, 97, 152], 0xba9876543210, 533),
  (true, [73, 30, 98, 144], 0xba9876543210, 534)
]

private def routeRows1176 : List (Bool × List Nat × Nat × Nat) := [
  (true, [73, 30, 98, 151], 0xba9876543210, 535),
  (true, [73, 30, 98, 152], 0xba9876543210, 536),
  (true, [73, 30, 117, 146], 0xba9876543210, 537),
  (true, [73, 30, 117, 151], 0xba9876543210, 538),
  (true, [73, 30, 118, 144], 0xba9876543210, 539),
  (true, [73, 30, 118, 145], 0xba9876543210, 540),
  (true, [73, 30, 118, 152], 0xba9876543210, 541),
  (true, [73, 30, 123, 144], 0xba9876543210, 542),
  (true, [73, 30, 123, 145], 0xba9876543210, 543),
  (true, [73, 30, 123, 152], 0xba9876543210, 544),
  (true, [73, 30, 124, 142], 0xba9876543210, 545),
  (true, [73, 30, 124, 146], 0xba9876543210, 546),
  (true, [73, 30, 124, 151], 0xba9876543210, 547),
  (true, [73, 30, 125, 144], 0xba9876543210, 548),
  (true, [73, 30, 125, 146], 0xba9876543210, 549),
  (true, [73, 30, 125, 151], 0xba9876543210, 550),
  (true, [73, 30, 125, 152], 0xba9876543210, 551),
  (true, [73, 88, 103, 151], 0xba9876543210, 552),
  (true, [73, 88, 103, 152], 0xba9876543210, 553),
  (true, [73, 88, 108, 146], 0xba9876543210, 554),
  (true, [73, 88, 108, 149], 0xba9876543210, 555),
  (true, [73, 90, 101, 151], 0xab9876543120, 552),
  (true, [73, 90, 101, 152], 0xab9876543120, 553),
  (true, [73, 90, 105, 147], 0xba9876543210, 556)
]

private def routeRows1200 : List (Bool × List Nat × Nat × Nat) := [
  (true, [73, 90, 105, 151], 0xba9876543210, 557),
  (true, [73, 90, 105, 152], 0xab9875643120, 557),
  (true, [73, 90, 107, 141], 0xba9876543210, 558),
  (true, [73, 90, 107, 144], 0xba9876543210, 559),
  (true, [73, 90, 107, 148], 0xab9867543120, 559),
  (true, [73, 90, 108, 141], 0xba9876543210, 560),
  (true, [73, 90, 108, 144], 0xba9876543210, 561),
  (true, [73, 90, 108, 148], 0xba9876543210, 562),
  (true, [73, 90, 109, 144], 0xab9857643120, 555),
  (true, [73, 90, 109, 148], 0xab9857643120, 554),
  (true, [73, 90, 110, 147], 0xab9857643120, 560),
  (true, [73, 90, 110, 151], 0xab9857643120, 561),
  (true, [73, 90, 110, 152], 0xab9857643120, 562),
  (true, [73, 90, 118, 144], 0xba9876543210, 563),
  (true, [73, 90, 118, 148], 0xba9876543210, 564),
  (true, [73, 90, 118, 152], 0xba8975643120, 564),
  (true, [73, 90, 121, 144], 0xba9876543210, 565),
  (true, [73, 90, 121, 151], 0xba9876543210, 566),
  (true, [73, 90, 121, 152], 0xba9876543210, 567),
  (true, [73, 90, 123, 144], 0xba8957643120, 567),
  (true, [73, 90, 123, 148], 0xba8957643120, 565),
  (true, [73, 90, 123, 152], 0xba8957643120, 566),
  (true, [73, 90, 124, 148], 0xba9876543210, 568),
  (true, [73, 90, 124, 151], 0xba9876543210, 569)
]

private def routeRows1224 : List (Bool × List Nat × Nat × Nat) := [
  (true, [73, 90, 125, 144], 0xba9876543210, 570),
  (true, [73, 90, 125, 148], 0xba9876543210, 571),
  (true, [73, 90, 125, 151], 0xba9876543210, 572),
  (true, [73, 90, 125, 152], 0xba9876543210, 573),
  (true, [73, 90, 130, 148], 0xba9876543210, 574),
  (true, [73, 90, 130, 151], 0xab8976543120, 574),
  (true, [73, 90, 132, 144], 0xba9876543210, 575),
  (true, [73, 90, 132, 148], 0xba9876543210, 576),
  (true, [73, 90, 132, 152], 0xab8975643120, 576),
  (true, [73, 90, 134, 144], 0xba9876543210, 577),
  (true, [73, 90, 134, 151], 0xab8967543120, 577),
  (true, [73, 90, 134, 152], 0xba9876543210, 578),
  (true, [73, 90, 135, 144], 0xba9876543210, 579),
  (true, [73, 90, 135, 151], 0xba9876543210, 580),
  (true, [73, 90, 135, 152], 0xba9876543210, 581),
  (true, [73, 90, 137, 144], 0xab8957643120, 581),
  (true, [73, 90, 137, 148], 0xab8957643120, 579),
  (true, [73, 90, 137, 152], 0xab8957643120, 580),
  (true, [73, 90, 138, 148], 0xba9876543210, 582),
  (true, [73, 90, 138, 151], 0xba9876543210, 583),
  (true, [73, 125, 139, 144], 0xba9876543210, 584),
  (true, [125, 8, 36, 58], 0xba9876543210, 585),
  (true, [125, 8, 36, 59], 0xab8967543120, 585),
  (true, [125, 8, 36, 82], 0xba9876543210, 586)
]

private def routeRows1248 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 8, 42, 54], 0x98ba65741320, 585),
  (true, [125, 8, 42, 59], 0xba9876543210, 587),
  (true, [125, 8, 42, 82], 0xba9876543210, 588),
  (true, [125, 8, 42, 136], 0xba9876543210, 589),
  (true, [125, 8, 45, 49], 0xb9a876542310, 585),
  (true, [125, 8, 45, 80], 0xba9876543210, 590),
  (true, [125, 8, 80, 95], 0xba9876543210, 591),
  (true, [125, 8, 82, 93], 0xb9a876542310, 591),
  (true, [125, 8, 82, 151], 0xba9876543210, 592),
  (true, [125, 26, 40, 58], 0xba9876543210, 593),
  (true, [125, 26, 40, 59], 0xba9876543210, 594),
  (true, [125, 26, 40, 71], 0xab8976543120, 594),
  (true, [125, 26, 40, 72], 0xab8976543120, 593),
  (true, [125, 26, 40, 82], 0xba9876543210, 595),
  (true, [125, 26, 40, 85], 0xab8976543120, 595),
  (true, [125, 26, 40, 92], 0xba9876543210, 596),
  (true, [125, 26, 40, 97], 0xba9876543210, 597),
  (true, [125, 26, 40, 132], 0xab8976543120, 596),
  (true, [125, 26, 40, 137], 0xab8976543120, 597),
  (true, [125, 26, 40, 139], 0xba9876543210, 598),
  (true, [125, 26, 40, 141], 0xba9876543210, 599),
  (true, [125, 26, 40, 142], 0xab8976543120, 599),
  (true, [125, 26, 40, 153], 0xba9876543210, 600),
  (true, [125, 26, 42, 52], 0xba9876543210, 601)
]

private def routeRows1272 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 42, 53], 0xba9876543210, 602),
  (true, [125, 26, 42, 59], 0xba9876543210, 603),
  (true, [125, 26, 42, 65], 0xb9a856743120, 602),
  (true, [125, 26, 42, 81], 0xba9876543210, 604),
  (true, [125, 26, 42, 82], 0xba9876543210, 605),
  (true, [125, 26, 42, 83], 0xba9876543210, 606),
  (true, [125, 26, 42, 88], 0xb9a856743120, 606),
  (true, [125, 26, 42, 92], 0xb9a856743120, 605),
  (true, [125, 26, 42, 97], 0xb9a856743120, 604),
  (true, [125, 26, 42, 138], 0xba9876543210, 607),
  (true, [125, 26, 42, 139], 0xba9876543210, 608),
  (true, [125, 26, 42, 144], 0xb9a856743120, 607),
  (true, [125, 26, 42, 153], 0xb9a856743120, 608),
  (true, [125, 26, 43, 52], 0xb9a875642310, 603),
  (true, [125, 26, 43, 58], 0xb9a875642310, 594),
  (true, [125, 26, 43, 59], 0x89ab67541230, 603),
  (true, [125, 26, 43, 61], 0x89ab67541230, 587),
  (true, [125, 26, 43, 65], 0x8a9b65742130, 594),
  (true, [125, 26, 43, 82], 0xba9876543210, 609),
  (true, [125, 26, 43, 83], 0xba9876543210, 610),
  (true, [125, 26, 43, 92], 0xba9876543210, 611),
  (true, [125, 26, 43, 97], 0xba9876543210, 612),
  (true, [125, 26, 43, 137], 0x89ab56743120, 612),
  (true, [125, 26, 43, 138], 0x89ab56743120, 611)
]

private def routeRows1296 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 43, 139], 0xba9876543210, 613),
  (true, [125, 26, 43, 141], 0x89ab56743120, 610),
  (true, [125, 26, 43, 144], 0x89ab56743120, 609),
  (true, [125, 26, 43, 153], 0xba9876543210, 614),
  (true, [125, 26, 45, 52], 0xb9a875642310, 602),
  (true, [125, 26, 45, 53], 0xba9876543210, 615),
  (true, [125, 26, 45, 65], 0x9b8a76542130, 602),
  (true, [125, 26, 45, 72], 0x9b8a76542130, 615),
  (true, [125, 26, 45, 77], 0xba9876543210, 616),
  (true, [125, 26, 45, 81], 0xba9876543210, 617),
  (true, [125, 26, 45, 85], 0xab8975643120, 617),
  (true, [125, 26, 45, 88], 0xba9876543210, 618),
  (true, [125, 26, 45, 97], 0xba9876543210, 619),
  (true, [125, 26, 45, 131], 0xab8975643120, 618),
  (true, [125, 26, 45, 138], 0xab8975643120, 619),
  (true, [125, 26, 45, 139], 0xba9876543210, 620),
  (true, [125, 26, 45, 144], 0xba9876543210, 621),
  (true, [125, 26, 45, 153], 0xba9876543210, 622),
  (true, [125, 26, 61, 77], 0xba9857643120, 588),
  (true, [125, 26, 61, 131], 0xba9857643120, 589),
  (true, [125, 26, 65, 77], 0xba9876543210, 623),
  (true, [125, 26, 65, 81], 0xba9876543210, 624),
  (true, [125, 26, 65, 82], 0xab8956743120, 623),
  (true, [125, 26, 65, 94], 0xba9876543210, 625)
]

private def routeRows1320 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 65, 95], 0xba9876543210, 626),
  (true, [125, 26, 65, 132], 0xab8956743120, 626),
  (true, [125, 26, 65, 137], 0xab8956743120, 625),
  (true, [125, 26, 65, 139], 0xba9876543210, 627),
  (true, [125, 26, 65, 151], 0xba9876543210, 628),
  (true, [125, 26, 65, 153], 0xba9876543210, 629),
  (true, [125, 26, 72, 81], 0xba9876543210, 630),
  (true, [125, 26, 72, 82], 0xba9876543210, 631),
  (true, [125, 26, 72, 137], 0x8a9b75643120, 631),
  (true, [125, 26, 72, 138], 0x8a9b75643120, 630),
  (true, [125, 26, 72, 139], 0xba9876543210, 632),
  (true, [125, 26, 77, 92], 0xba9876543210, 633),
  (true, [125, 26, 77, 95], 0xba9876543210, 634),
  (true, [125, 26, 77, 97], 0xba9876543210, 635),
  (true, [125, 26, 77, 137], 0xba9876543210, 636),
  (true, [125, 26, 77, 138], 0xba9876543210, 637),
  (true, [125, 26, 77, 139], 0xba9876543210, 638),
  (true, [125, 26, 77, 144], 0xba9876543210, 639),
  (true, [125, 26, 77, 151], 0xba9876543210, 640),
  (true, [125, 26, 77, 152], 0xba9876543210, 641),
  (true, [125, 26, 78, 137], 0xba9876543210, 642),
  (true, [125, 26, 78, 138], 0xba9876543210, 643),
  (true, [125, 26, 81, 92], 0xb9a875642310, 634),
  (true, [125, 26, 81, 95], 0xba9876543210, 644)
]

private def routeRows1344 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 81, 97], 0xba9876543210, 645),
  (true, [125, 26, 81, 129], 0xba9876543210, 646),
  (true, [125, 26, 81, 132], 0xba9876543210, 647),
  (true, [125, 26, 81, 139], 0xba9876543210, 648),
  (true, [125, 26, 81, 144], 0xba9876543210, 649),
  (true, [125, 26, 81, 151], 0xba9876543210, 650),
  (true, [125, 26, 81, 152], 0xba9876543210, 651),
  (true, [125, 26, 82, 94], 0xba9876543210, 652),
  (true, [125, 26, 82, 97], 0xba9876543210, 653),
  (true, [125, 26, 82, 129], 0xba9876543210, 654),
  (true, [125, 26, 82, 132], 0xba9876543210, 655),
  (true, [125, 26, 82, 139], 0xba9876543210, 656),
  (true, [125, 26, 82, 144], 0xba9876543210, 657),
  (true, [125, 26, 82, 151], 0xba9876543210, 658),
  (true, [125, 26, 82, 152], 0xba9876543210, 659),
  (true, [125, 26, 83, 132], 0xba9876543210, 660),
  (true, [125, 26, 85, 92], 0xb9a875642310, 635),
  (true, [125, 26, 85, 94], 0xb9a875642310, 653),
  (true, [125, 26, 85, 95], 0xb9a875642310, 645),
  (true, [125, 26, 85, 137], 0xba9876543210, 661),
  (true, [125, 26, 85, 138], 0xba9876543210, 662),
  (true, [125, 26, 85, 139], 0xba9876543210, 663),
  (true, [125, 26, 85, 144], 0xba9876543210, 664),
  (true, [125, 26, 85, 151], 0xba9876543210, 665)
]

private def routeRows1368 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 26, 85, 152], 0xba9876543210, 666),
  (true, [125, 26, 131, 151], 0xba9876543210, 667),
  (true, [125, 26, 132, 144], 0xba9876543210, 668),
  (true, [125, 26, 132, 152], 0xba9876543210, 669),
  (true, [125, 26, 132, 153], 0xba9876543210, 670),
  (true, [125, 26, 137, 144], 0xb9a875642310, 669),
  (true, [125, 26, 137, 152], 0xba9876543210, 671),
  (true, [125, 26, 137, 153], 0xba9876543210, 672),
  (true, [125, 26, 138, 142], 0xb9a875642310, 667),
  (true, [125, 26, 138, 151], 0xba9876543210, 673),
  (true, [125, 26, 138, 153], 0xba9876543210, 674),
  (true, [125, 26, 139, 144], 0xb9a875642310, 670),
  (true, [125, 26, 139, 151], 0xb9a875642310, 674),
  (true, [125, 26, 139, 152], 0xb9a875642310, 672),
  (true, [125, 26, 139, 153], 0xba9876543210, 675),
  (true, [125, 77, 92, 130], 0xba9876543210, 676),
  (true, [125, 77, 92, 134], 0xba9876543210, 677),
  (true, [125, 77, 92, 137], 0xba9876543210, 678),
  (true, [125, 77, 92, 138], 0xba9876543210, 679),
  (true, [125, 77, 92, 146], 0xa8b976542130, 676),
  (true, [125, 77, 92, 149], 0xb9a875643120, 677),
  (true, [125, 77, 92, 151], 0xb9a875643120, 679),
  (true, [125, 77, 92, 152], 0xb9a875643120, 678),
  (true, [125, 77, 95, 130], 0xab8975642310, 677)
]

private def routeRows1392 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 77, 95, 134], 0xba9876543210, 680),
  (true, [125, 77, 95, 137], 0xba9876543210, 681),
  (true, [125, 77, 95, 138], 0xba9876543210, 682),
  (true, [125, 77, 95, 144], 0xba9876543210, 683),
  (true, [125, 77, 95, 146], 0xa8b956742130, 682),
  (true, [125, 77, 95, 148], 0xba9876543210, 684),
  (true, [125, 77, 95, 149], 0xa8b956742130, 679),
  (true, [125, 77, 97, 130], 0xab8975642310, 679),
  (true, [125, 77, 97, 134], 0xab8975642310, 682),
  (true, [125, 77, 97, 137], 0xb9a857643120, 683),
  (true, [125, 77, 97, 138], 0xb9a857643120, 684),
  (true, [125, 77, 97, 146], 0xb9a857643120, 682),
  (true, [125, 77, 97, 149], 0xb9a857643120, 681),
  (true, [125, 77, 97, 151], 0xa8b967542130, 677),
  (true, [125, 77, 97, 152], 0xa8b967542130, 680),
  (true, [125, 77, 98, 130], 0xab8975642310, 678),
  (true, [125, 77, 98, 134], 0xab8975642310, 681),
  (true, [125, 77, 98, 137], 0xba9876543210, 685),
  (true, [125, 77, 98, 138], 0x9b8a56741320, 683),
  (true, [125, 77, 98, 144], 0x98ba76541230, 683),
  (true, [125, 77, 98, 148], 0xa8b965742130, 685),
  (true, [125, 77, 98, 151], 0xa8b965742130, 681),
  (true, [125, 77, 98, 152], 0xa8b965742130, 678),
  (true, [125, 77, 139, 144], 0xba9876543210, 686)
]

private def routeRows1416 : List (Bool × List Nat × Nat × Nat) := [
  (true, [125, 77, 139, 146], 0xba9876543210, 687),
  (true, [125, 77, 139, 148], 0xba9876543210, 688),
  (true, [125, 77, 139, 149], 0xba9876543210, 689)
]

private def routes : List (Bool × List Nat × Nat × Nat) :=
  routeRows0 ++
  routeRows24 ++
  routeRows48 ++
  routeRows72 ++
  routeRows96 ++
  routeRows120 ++
  routeRows144 ++
  routeRows168 ++
  routeRows192 ++
  routeRows216 ++
  routeRows240 ++
  routeRows264 ++
  routeRows288 ++
  routeRows312 ++
  routeRows336 ++
  routeRows360 ++
  routeRows384 ++
  routeRows408 ++
  routeRows432 ++
  routeRows456 ++
  routeRows480 ++
  routeRows504 ++
  routeRows528 ++
  routeRows552 ++
  routeRows576 ++
  routeRows600 ++
  routeRows624 ++
  routeRows648 ++
  routeRows672 ++
  routeRows696 ++
  routeRows720 ++
  routeRows744 ++
  routeRows768 ++
  routeRows792 ++
  routeRows816 ++
  routeRows840 ++
  routeRows864 ++
  routeRows888 ++
  routeRows912 ++
  routeRows936 ++
  routeRows960 ++
  routeRows984 ++
  routeRows1008 ++
  routeRows1032 ++
  routeRows1056 ++
  routeRows1080 ++
  routeRows1104 ++
  routeRows1128 ++
  routeRows1152 ++
  routeRows1176 ++
  routeRows1200 ++
  routeRows1224 ++
  routeRows1248 ++
  routeRows1272 ++
  routeRows1296 ++
  routeRows1320 ++
  routeRows1344 ++
  routeRows1368 ++
  routeRows1392 ++
  routeRows1416


private def orbitArray : Array (Nat × Nat × Nat) := orbitBytes.toArray
private def edgeImageIndex (p j : Nat) : Nat := (edgeImageBits >>> (90 * p + 5 * j)) &&& 31

private def wordBits : Nat := 0x8400202108080602008048201028040200218008200128004200028000600004800104104100504004050101044040100414010100144004100044000500003000088102200488002060081082040080812020080182004080082000480001108044021100042401081042001010840401009040201001040021000028200a008280008a00220808800208208200202808080200808008200006100180406000148005020140004210108004120104004020100404000084202104084002090082102080081402048081002010080202004080001208048101200042801084042001060041201040040801008040101000028400a040280009200241009000218008500210008200204008040200006100182006000148005080140004a00124004800108004100102004000084002080081002000048001080041001000028000900021000800018000500012000400008000100002000040000
private def supportBits : Nat := 0xf00fc0fa0e80fc0fa0d80f60e40f60d40e20d20c00f00fc0fa0e80fc0fa0b80f60e40f60b40e20b20a00f00fc0fa0e80fc0fa0780f60e40f60740e20720600fc0fa0d80fc0fa0b80f60d40f60b40d20b20900fc0fa0d80fc0fa0780f60d40f60740d20720500fc0fa0b80fc0fa0780f60b40f60740b20720300ee0de0cc0ee0be0ac0de0be09c0ca0aa09a0880ee0de0cc0ee07e06c0de07e05c0ca06a05a0480ee0be0ac0ee07e06c0be07e03c0aa06a03a0280de0be09c0de07e05c0be07e03c09a05a03a0180c60a60960840c60660560440a60660360240960560360140820420220120000

private def supportAt (c : Nat) : Nat := (supportBits >>> (12*c)) &&& 4095
private def wordAt (c : Nat) : Nat := (wordBits >>> (18*c)) &&& 262143

set_option maxHeartbeats 0 in
private theorem accessCols (c : Nat) (hc : c < orbitBytes.length) :
    wordAt c = orbitBytes[c].1 ∧ supportAt c = orbitBytes[c].2.1 := by
  have h : (List.range orbitBytes.length).all (fun j =>
    let x := orbitBytes[j]?.getD (0,0,0)
    (wordAt j == x.1) && (supportAt j == x.2.1)) = true := by decide +kernel
  have hs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc))
  rw [List.getElem?_eq_getElem hc] at hs
  exact ⟨beq_iff_eq.mp hs.1, beq_iff_eq.mp hs.2⟩

private def imageBlock : Nat → Nat
  | 0 => 0x7d6c6b6a6f6e6d67666968646563995554535251504f4e4d4c4b4a498b8786858a8988828184837f807e6261605f5e5d5c5b5a59585756959493989796908f92918d8e8c7978777c7b7a7473767571727020211f1b1a191e1d1c181617154142404445434748463d3e3f3c2827262d2e2c2a2b29232524223534333a3b393738363032312f08060705121314110a0c0b090e100f0d01040203007d6c6b6a6f6e6d676669686465638b8786858a8988828184837f807e995554535251504f4e4d4c4b4a49959493989796908f92918d8e8c6261605f5e5d5c5b5a595857567c7b7a797877767574737271704142404445434748463d3e3f3c20211f1b1a191e1d1c181617152d2e2c2827262b2a29252324223a3b393534333837363230312f12131411080607050c0a0b09100e0f0d04010203008b8786858a8988828184837f807e995554535251504f4e4d4c4b4a497d6c6b6a6f6e6d676669686465637c7b7a797877767574737271709897969594939291908f8e8d8c5f5e5d6261605a595c5b5758562d2e2c2827262b2a29252324224445434142404847463e3d3f3c1b1a1920211f1d1e1c161817153837363b3a393435333132302f0c0a0b0913121411060807050f100e0d02040103008b8786858a8988828184837f807e7d6c6b6a6f6e6d67666968646563995554535251504f4e4d4c4b4a499897969594939291908f8e8d8c7c7b7a797877767574737271706261605f5e5d5c5b5a595857564445434142404847463e3d3f3c2d2e2c2827262b2a292523242220211f1b1a191e1d1c181617153b3a393837363534333231302f131214110c0a0b0908060705100f0e0d04020103008b6261605f5e5d5c5b5a595857567d6f6e6d6c6b6a6968676665646399959493989796908f92918d8e8c5251505554534d4c4f4e4a4b497978777c7b7a747376757172708786858a8988828184837f807e1e1d1c21201f1a1b19171816153534333a3b393738363032312f4241404748464445433d3f3e3c2728262a2b292d2e2c23242522070806050e100f0d121413110a0b0c0901030402008b6261605f5e5d5c5b5a5958575699959493989796908f92918d8e8c7d6f6e6d6c6b6a696867666564637978777c7b7a747376757172705251505554534d4c4f4e4a4b498a898887868584838281807f7e3534333a3b393738363032312f1e1d1c21201f1a1b19171816154748464241404544433f3d3e3c2a2b292728262e2d2c242325220e100f0d07080605141213110b0a0c0903010402007d6f6e6d6c6b6a696867666564638b6261605f5e5d5c5b5a5958575699959493989796908f92918d8e8c5554535251504f4e4d4c4b4a498786858a8988828184837f807e7978777c7b7a7473767571727021201f1e1d1c1b1a19181716154241404748464445433d3f3e3c3534333a3b393738363032312f2827262d2e2c2a2b292325242208070605121413110e100f0d0a0c0b0901040302007d6f6e6d6c6b6a6968676665646399959493989796908f92918d8e8c8b6261605f5e5d5c5b5a595857568786858a8988828184837f807e5554535251504f4e4d4c4b4a497c7b7a797877767574737271704241404748464445433d3f3e3c21201f1e1d1c1b1a19181716153a3b393534333837363230312f2d2e2c2827262b2a29252324221214131108070605100e0f0d0c0a0b09040103020099959493989796908f92918d8e8c8b6261605f5e5d5c5b5a595857567d6f6e6d6c6b6a696867666564637c7b7a797877767574737271708a898887868584838281807f7e5251505554534d4c4f4e4a4b493a3b393534333837363230312f4748464241404544433f3d3e3c1e1d1c21201f1a1b19171816152b2a292e2d2c27282624252322100e0f0d14121311070806050b0c0a09030401020099959493989796908f92918d8e8c7d6f6e6d6c6b6a696867666564638b6261605f5e5d5c5b5a595857568a898887868584838281807f7e7c7b7a797877767574737271705554535251504f4e4d4c4b4a494748464241404544433f3d3e3c3a3b393534333837363230312f21201f1e1d1c1b1a19181716152e2d2c2b2a292827262524232214121311100e0f0d080706050c0b0a0904030102007d7c7b7a797877767574737271708b8a898887868584838281807f7e999897969594939291908f8e8d8c5251505554534d4c4f4e4a4b495f5e5d6261605a595c5b5758566c6b6a6f6e6d676669686465632b2a292e2d2c272826242523223837363b3a393435333132302f4544434847464142403e3f3d3c1a1b191d1e1c20211f161718150b0c0a090f100e0d131412110607080502030401007d7c7b7a79787776757473727170999897969594939291908f8e8d8c8b8a898887868584838281807f7e5f5e5d6261605a595c5b5758565251505554534d4c4f4e4a4b496f6e6d6c6b6a696867666564633837363b3a393435333132302f2b2a292e2d2c272826242523224847464544434241403f3e3d3c1d1e1c1a1b1921201f171618150f100e0d0b0c0a09141312110706080503020401008b8a898887868584838281807f7e7d7c7b7a79787776757473727170999897969594939291908f8e8d8c5554535251504f4e4d4c4b4a496c6b6a6f6e6d676669686465635f5e5d6261605a595c5b5758562e2d2c2b2a29282726252423224544434847464142403e3f3d3c3837363b3a393435333132302f1b1a1920211f1d1e1c161817150c0b0a09131412110f100e0d0608070502040301008b8a898887868584838281807f7e999897969594939291908f8e8d8c7d7c7b7a797877767574737271706c6b6a6f6e6d676669686465635554535251504f4e4d4c4b4a496261605f5e5d5c5b5a595857564544434847464142403e3f3d3c2e2d2c2b2a29282726252423223b3a393837363534333231302f20211f1b1a191e1d1c18161715131412110c0b0a09100f0e0d080607050402030100999897969594939291908f8e8d8c7d7c7b7a797877767574737271708b8a898887868584838281807f7e6261605f5e5d5c5b5a595857566f6e6d6c6b6a696867666564635251505554534d4c4f4e4a4b493b3a393837363534333231302f4847464544434241403f3e3d3c2b2a292e2d2c272826242523221e1d1c21201f1a1b1917181615100f0e0d141312110b0c0a09070806050304020100999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
  | 1 => 0x9998908f959291949397968d8e8c8b5f5c5b625a5961605e5d5857567d6c69686f67666e6d6b6a6564637976757c74737b7a78777271708784838a828189888685807f7e554d4c524f4e515054534a4b494748461e1d1c2b2a29100e0f0d3a3b3921201f2e2d2c14121311353433424140272826070806053837364544431a1b190b0c0a093230312f3f3d3e3c171816152425232203040102009998908f959291949397968d8e8c7d6c69686f67666e6d6b6a6564638b5f5c5b625a5961605e5d5857568784838a828189888685807f7e7976757c74737b7a7877727170524f4e554d4c545351504b4a493a3b3921201f2e2d2c141213114748461e1d1c2b2a29100e0f0d424140353433282726080706054544433837361b1a190c0b0a093f3d3e3c3230312f181716152524232204030102007d7976757c74737b7a78777271708b8784838a828189888685807f7e9995929198908f979694938e8d8c554d4c524f4e515054534a4b49625a595f5c5b5e5d61605758566f67666c69686b6a6e6d6465633837364544431a1b190b0c0a092b2a294847461d1e1c0f100e0d2e2d2c3b3a3920211f1314121127282634353341424006070805242523223132302f3e3f3d3c1617181502030401007d7976757c74737b7a78777271709995929198908f979694938e8d8c8b8784838a828189888685807f7e625a595f5c5b5e5d6160575856554d4c524f4e515054534a4b496c69686f67666e6d6b6a6564632b2a294847461d1e1c0f100e0d3837364544431a1b190b0c0a093b3a392e2d2c21201f14131211343533272826424140070608053132302f242523223f3e3d3c1716181503020401008b8784838a828189888685807f7e7d7976757c74737b7a78777271709995929198908f979694938e8d8c524f4e554d4c545351504b4a496f67666c69686b6a6e6d646563625a595f5c5b5e5d61605758564544433837361b1a190c0b0a092e2d2c3b3a3920211f131412112b2a294847461d1e1c0f100e0d28272641424034353306080705252423223e3f3d3c3132302f1618171502040301008b8784838a828189888685807f7e9995929198908f979694938e8d8c7d7976757c74737b7a78777271706f67666c69686b6a6e6d646563524f4e554d4c545351504b4a495f5c5b625a5961605e5d5857562e2d2c3b3a3920211f131412114544433837361b1a190c0b0a094847462b2a291e1d1c100f0e0d414240282726353433080607053e3f3d3c252423223231302f1816171504020301009995929198908f979694938e8d8c7d7976757c74737b7a78777271708b8784838a828189888685807f7e5f5c5b625a5961605e5d5857566c69686f67666e6d6b6a656463554d4c524f4e515054534a4b494847462b2a291e1d1c100f0e0d3b3a392e2d2c21201f141312113837364544431a1b190b0c0a09353433424140272826070806053231302f3f3e3d3c242523221718161503040201009995929198908f979694938e8d8c8b8784838a828189888685807f7e7d7976757c74737b7a78777271706c69686f67666e6d6b6a6564635f5c5b625a5961605e5d585756524f4e554d4c545351504b4a493b3a392e2d2c21201f141312114847462b2a291e1d1c100f0e0d4544433837361b1a190c0b0a09424140353433282726080706053f3e3d3c3231302f25242322181716150403020100995251505554534d4c4f4e4a4b498b5f5e5d6261605a595c5b5758567d7978777c7b7a747376757172706c6b6a6f6e6d676669686465638786858a8988828184837f807e959493989796908f92918d8e8c1a1b191d1e1c20211f161718152728262a2b292d2e2c232425223435333738363a3b393031322f4142404445434748463d3e3f3c060708050a0b0c090e0f100d121314110102030400995251505554534d4c4f4e4a4b497d7978777c7b7a747376757172708b5f5e5d6261605a595c5b5758568786858a8988828184837f807e6c6b6a6f6e6d676669686465639897969594939291908f8e8d8c2728262a2b292d2e2c232425221a1b191d1e1c20211f161718153738363435333b3a393130322f4445434142404847463e3d3f3c0a0b0c09060708050f0e100d1312141102010304008b5f5e5d6261605a595c5b575856995251505554534d4c4f4e4a4b497d7978777c7b7a747376757172706f6e6d6c6b6a69686766656463959493989796908f92918d8e8c8786858a8988828184837f807e1d1e1c1a1b1921201f171618153435333738363a3b393031322f2728262a2b292d2e2c232425224241404748464445433d3f3e3c070608050e0f100d0a0b0c091214131101030204008b5f5e5d6261605a595c5b5758567d7978777c7b7a74737675717270995251505554534d4c4f4e4a4b49959493989796908f92918d8e8c6f6e6d6c6b6a696867666564638a898887868584838281807f7e3435333738363a3b393031322f1d1e1c1a1b1921201f171618152a2b292728262e2d2c242325224748464241404544433f3d3e3c0e0f100d070608050b0a0c091412131103010204007d7978777c7b7a74737675717270995251505554534d4c4f4e4a4b498b5f5e5d6261605a595c5b5758568a898887868584838281807f7e9897969594939291908f8e8d8c6c6b6a6f6e6d676669686465632a2b292728262e2d2c242325223738363435333b3a393130322f1a1b191d1e1c20211f161718154544434847464142403e3f3d3c0b0a0c090f0e100d060708051314121102030104007d7978777c7b7a747376757172708b5f5e5d6261605a595c5b575856995251505554534d4c4f4e4a4b499897969594939291908f8e8d8c8a898887868584838281807f7e6f6e6d6c6b6a696867666564633738363435333b3a393130322f2a2b292728262e2d2c242325221d1e1c1a1b1921201f171618154847464544434241403f3e3d3c0f0e100d0b0a0c0907060805141312110302010400995554535251504f4e4d4c4b4a497d6c6b6a6f6e6d676669686465638b8786858a8988828184837f807e5f5e5d6261605a595c5b5758567978777c7b7a74737675717270959493989796908f92918d8e8c1b1a1920211f1d1e1c161817152827262d2e2c2a2b29232524224142404445434748463d3e3f3c3435333738363a3b393031322f060807050a0c0b09121314110e0f100d0102040300995554535251504f4e4d4c4b4a498b8786858a8988828184837f807e7d6c6b6a6f6e6d676669686465637978777c7b7a747376757172705f5e5d6261605a595c5b5758569897969594939291908f8e8d8c2827262d2e2c2a2b29232524221b1a1920211f1d1e1c161817154445434142404847463e3d3f3c3738363435333b3a393130322f0a0c0b0906080705131214110f0e100d0201040300
  | 2 => 0x99554d4c524f4e515054534a4b498b625a595f5c5b5e5d61605758567d7c747379767578777b7a7172706f67666c69686b6a6e6d6465638a8281878483868589887f807e98908f959291949397968d8e8c272826343533414240060708051a1b193738364445430a0b0c091d1e1c2a2b294748460e0f100d20211f2d2e2c3a3b391213141116171815232425223031322f3d3e3f3c010203040099554d4c524f4e515054534a4b497d7c747379767578777b7a7172708b625a595f5c5b5e5d61605758568a8281878483868589887f807e6f67666c69686b6a6e6d64656395929198908f979694938e8d8c1a1b193738364445430a0b0c09272826343533414240060708052a2b291d1e1c4847460f0e100d2d2e2c20211f3b3a391312141123242522161718153130322f3e3d3f3c02010304008b625a595f5c5b5e5d616057585699554d4c524f4e515054534a4b497d7c747379767578777b7a7172706c69686f67666e6d6b6a65646398908f959291949397968d8e8c8a8281878483868589887f807e343533272826424140070608051d1e1c2a2b294748460e0f100d1a1b193738364445430a0b0c0921201f3a3b392d2e2c12141311171618153031322f232425223d3f3e3c01030204008b625a595f5c5b5e5d61605758567d7c747379767578777b7a71727099554d4c524f4e515054534a4b4998908f959291949397968d8e8c6c69686f67666e6d6b6a6564638784838a828189888685807f7e1d1e1c2a2b294748460e0f100d343533272826424140070608053738361a1b194544430b0a0c093a3b3921201f2e2d2c141213113031322f17161815242325223f3d3e3c03010204007d7c747379767578777b7a71727099554d4c524f4e515054534a4b498b625a595f5c5b5e5d61605758568784838a828189888685807f7e95929198908f979694938e8d8c6f67666c69686b6a6e6d6465633738361a1b194544430b0a0c092a2b291d1e1c4847460f0e100d272826343533414240060708052e2d2c3b3a3920211f13141211242325223130322f161718153e3f3d3c02030104007d7c747379767578777b7a7172708b625a595f5c5b5e5d616057585699554d4c524f4e515054534a4b4995929198908f979694938e8d8c8784838a828189888685807f7e6c69686f67666e6d6b6a6564632a2b291d1e1c4847460f0e100d3738361a1b194544430b0a0c09343533272826424140070608053b3a392e2d2c21201f141312113130322f24232522171618153f3e3d3c030201040099524f4e554d4c545351504b4a497d6f67666c69686b6a6e6d6465638b8a8281878483868589887f807e625a595f5c5b5e5d61605758567c747379767578777b7a71727098908f959291949397968d8e8c282726414240343533060807051b1a194445433738360a0c0b0920211f2d2e2c3a3b39121314111d1e1c2a2b294748460e0f100d16181715232524223d3e3f3c3031322f010204030099524f4e554d4c545351504b4a498b8a8281878483868589887f807e7d6f67666c69686b6a6e6d6465637c747379767578777b7a717270625a595f5c5b5e5d616057585695929198908f979694938e8d8c1b1a194445433738360a0c0b09282726414240343533060807052d2e2c20211f3b3a39131214112a2b291d1e1c4847460f0e100d23252422161817153e3d3f3c3130322f02010403007d6f67666c69686b6a6e6d64656399524f4e554d4c545351504b4a498b8a8281878483868589887f807e5f5c5b625a5961605e5d58575698908f959291949397968d8e8c7c747379767578777b7a7172704142402827263534330806070520211f2d2e2c3a3b39121314111b1a194445433738360a0c0b091e1d1c4748462a2b290e100f0d181617153d3e3f3c232524223032312f01040203007d6f67666c69686b6a6e6d6465638b8a8281878483868589887f807e99524f4e554d4c545351504b4a4998908f959291949397968d8e8c5f5c5b625a5961605e5d5857567976757c74737b7a787772717020211f2d2e2c3a3b3912131411414240282726353433080607054445431b1a193837360c0a0b094748461e1d1c2b2a29100e0f0d3d3e3f3c18161715252324223230312f04010203008b8a8281878483868589887f807e99524f4e554d4c545351504b4a497d6f67666c69686b6a6e6d6465637976757c74737b7a787772717095929198908f979694938e8d8c625a595f5c5b5e5d61605758564445431b1a193837360c0a0b092d2e2c20211f3b3a3913121411282726414240343533060807052b2a294847461d1e1c0f100e0d252324223e3d3f3c161817153132302f02040103008b8a8281878483868589887f807e7d6f67666c69686b6a6e6d64656399524f4e554d4c545351504b4a4995929198908f979694938e8d8c7976757c74737b7a78777271705f5c5b625a5961605e5d5857562d2e2c20211f3b3a39131214114445431b1a193837360c0a0b09414240282726353433080607054847462b2a291e1d1c100f0e0d3e3d3f3c25232422181617153231302f04020103008b5f5c5b625a5961605e5d5857567d6c69686f67666e6d6b6a6564639998908f959291949397968d8e8c554d4c524f4e515054534a4b497c747379767578777b7a7172708a8281878483868589887f807e353433424140272826070806051e1d1c4748462a2b290e100f0d21201f3a3b392d2e2c121413111a1b193738364445430a0b0c09171816153032312f3d3f3e3c2324252201030402008b5f5c5b625a5961605e5d5857569998908f959291949397968d8e8c7d6c69686f67666e6d6b6a6564637c747379767578777b7a717270554d4c524f4e515054534a4b498784838a828189888685807f7e1e1d1c4748462a2b290e100f0d353433424140272826070806053a3b3921201f2e2d2c141213113738361a1b194544430b0a0c093032312f171816153f3d3e3c2423252203010402007d6c69686f67666e6d6b6a6564638b5f5c5b625a5961605e5d5857569998908f959291949397968d8e8c524f4e554d4c545351504b4a498a8281878483868589887f807e7c747379767578777b7a7172704241403534332827260807060521201f3a3b392d2e2c121413111e1d1c4748462a2b290e100f0d1b1a194445433738360a0c0b09181716153d3f3e3c3032312f2325242201040302007d6c69686f67666e6d6b6a6564639998908f959291949397968d8e8c8b5f5c5b625a5961605e5d5857568a8281878483868589887f807e524f4e554d4c545351504b4a497976757c74737b7a787772717021201f3a3b392d2e2c12141311424140353433282726080706054748461e1d1c2b2a29100e0f0d4445431b1a193837360c0a0b093d3f3e3c181716153230312f252324220401030200
  | 3 => 0x7d6b6c6a6e6f6d69646765666863995455535152504d4b4f4a4e4c498b868785898a88847f828081837e6162605e5f5d5a585c575b5956949593979896928d908e8f918c7879777b7c7a767174727375701b1e18201d16211a171f191c1544473d41483e42453f4043463c2d2a23282b25272e24262c29223a3730353832343b313339362f120a0e01080c100406130f0207140b030511090d007d6b6c6a6e6f6d696467656668638b868785898a88847f828081837e995455535152504d4b4f4a4e4c49949593979896928d908e8f918c6162605e5f5d5a585c575b59567b7c7a7879777472767175737044473d41483e42453f4043463c1b1e18201d16211a171f191c15282b252d2a232e27242c2629223538323a37303b34313933362f080c1004120a0e0113060f0214070b031105090d008b868785898a88847f828081837e995455535152504d4b4f4a4e4c497d6b6c6a6e6f6d696467656668637b7c7a78797774727671757370979896949593908e928d918f8c5e5f5d6162605c575a58595b56282b252d2a232e27242c26292241483e44473d45423f4340463c201d161b1e181a2117191f1c153b3431383532373a303639332f13060f020c0810040a120e010b1407030911050d008b868785898a88847f828081837e7d6b6c6a6e6f6d69646765666863995455535152504d4b4f4a4e4c49979896949593908e928d918f8c7b7c7a787977747276717573706162605e5f5d5a585c575b595641483e44473d45423f4340463c282b252d2a232e27242c2629221b1e18201d16211a171f191c153835323b34313a37303936332f0c08100413060f02120a0e01140b07031109050d008b6162605e5f5d5a585c575b59567d6e6f6d6b6c6a6765696468666399949593979896928d908e8f918c5152505455534f4a4d4b4c4e497879777b7c7a76717472737570868785898a88847f828081837e211a171e1b181d20161c1f19153a3730353832343b313339362f47443d42453f41483e4046433c2a2d23272e24282b2526292c220e120a0107140b0308100c04060f1302050d1109008b6162605e5f5d5a585c575b595699949593979896928d908e8f918c7d6e6f6d6b6c6a676569646866637879777b7c7a767174727375705152505455534f4a4d4b4c4e49898a888687858280847f83817e3a3730353832343b313339362f211a171e1b181d20161c1f191542453f47443d48413e4640433c272e242a2d232b282529262c2207140b030e120a0110080c040f0613020d051109007d6e6f6d6b6c6a676569646866638b6162605e5f5d5a585c575b595699949593979896928d908e8f918c5455535152504d4b4f4a4e4c49868785898a88847f828081837e7879777b7c7a767174727375701e1b18211a17201d161f1c191547443d42453f41483e4046433c3a3730353832343b313339362f2d2a23282b25272e24262c2922120e0a0108100c0407140b0306130f0205110d09007d6e6f6d6b6c6a6765696468666399949593979896928d908e8f918c8b6162605e5f5d5a585c575b5956868785898a88847f828081837e5455535152504d4b4f4a4e4c497b7c7a7879777472767175737047443d42453f41483e4046433c1e1b18211a17201d161f1c19153538323a37303b34313933362f282b252d2a232e27242c26292208100c04120e0a0114070b0313060f0211050d090099949593979896928d908e8f918c8b6162605e5f5d5a585c575b59567d6e6f6d6b6c6a676569646866637b7c7a78797774727671757370898a888687858280847f83817e5152505455534f4a4d4b4c4e493538323a37303b34313933362f42453f47443d48413e4640433c211a171e1b181d20161c1f19152e27242b28252a2d23292c262214070b0310080c040e120a010f1306020d1105090099949593979896928d908e8f918c7d6e6f6d6b6c6a676569646866638b6162605e5f5d5a585c575b5956898a888687858280847f83817e7b7c7a787977747276717573705455535152504d4b4f4a4e4c4942453f47443d48413e4640433c3538323a37303b34313933362f1e1b18211a17201d161f1c19152b28252e27242d2a232c29262210080c0414070b03120e0a01130f0602110d0509007d7b7c7a787977747276717573708b898a888687858280847f83817e99979896949593908e928d918f8c5152505455534f4a4d4b4c4e495e5f5d6162605c575a58595b566b6c6a6e6f6d696467656668632e27242b28252a2d23292c26223b3431383532373a303639332f48413e45423f44473d4346403c1d20161a21171b1e18191c1f150f1306020b1407030c1008040a0e1201090d1105007d7b7c7a7879777472767175737099979896949593908e928d918f8c8b898a888687858280847f83817e5e5f5d6162605c575a58595b565152505455534f4a4d4b4c4e496e6f6d6b6c6a676569646866633b3431383532373a303639332f2e27242b28252a2d23292c262245423f48413e47443d4643403c1a21171d20161e1b181c191f150b1407030f130602100c08040e0a12010d091105008b898a888687858280847f83817e7d7b7c7a7879777472767175737099979896949593908e928d918f8c5455535152504d4b4f4a4e4c496b6c6a6e6f6d696467656668635e5f5d6162605c575a58595b562b28252e27242d2a232c29262248413e45423f44473d4346403c3b3431383532373a303639332f201d161b1e181a2117191f1c15130f06020c1008040b1407030a120e0109110d05008b898a888687858280847f83817e99979896949593908e928d918f8c7d7b7c7a787977747276717573706b6c6a6e6f6d696467656668635455535152504d4b4f4a4e4c496162605e5f5d5a585c575b595648413e45423f44473d4346403c2b28252e27242d2a232c2926223835323b34313a37303936332f1b1e18201d16211a171f191c150c100804130f0602140b0703120a0e0111090d050099979896949593908e928d918f8c7d7b7c7a787977747276717573708b898a888687858280847f83817e6162605e5f5d5a585c575b59566e6f6d6b6c6a676569646866635152505455534f4a4d4b4c4e493835323b34313a37303936332f45423f48413e47443d4643403c2e27242b28252a2d23292c2622211a171e1b181d20161c1f1915140b0703100c08040f1306020e120a010d1109050099979896949593908e928d918f8c8b898a888687858280847f83817e7d7b7c7a787977747276717573706e6f6d6b6c6a676569646866636162605e5f5d5a585c575b59565455535152504d4b4f4a4e4c4945423f48413e47443d4643403c3835323b34313a37303936332f2b28252e27242d2a232c2926221e1b18211a17201d161f1c1915100c0804140b0703130f0602120e0a01110d090500
  | 4 => 0x9997928d94908e959398968f918c8b5e5a58615c5762605f5d5b59567d6b67656e69646f6d6c6a6866637874727b76717c7a797775737086828089847f8a88878583817e544f4a514d4b525055534c4e4942453f211a172e272414070b033538321e1b182b282510080c043a373047443d2a2d230e120a013b343148413e1d20160f1306023933362f4640433c1c1f1915292c26220d110509009997928d94908e959398968f918c7d6b67656e69646f6d6c6a6866638b5e5a58615c5762605f5d5b595686828089847f8a88878583817e7874727b76717c7a7977757370514d4b544f4a555352504e4c493538321e1b182b282510080c0442453f211a172e272414070b0347443d3a37302d2a23120e0a0148413e3b3431201d16130f06024640433c3933362f1f1c19152c292622110d0509007d7874727b76717c7a79777573708b86828089847f8a88878583817e9994908e97928d98969593918f8c544f4a514d4b525055534c4e49615c575e5a585f5d6260595b566e69646b67656c6a6f6d6668633b343148413e1d20160f1306022e272445423f1a21170b1407032b28253835321b1e180c1008042a2d23373a3044473d0a0e1201292c26223639332f4346403c191c1f15090d1105007d7874727b76717c7a79777573709994908e97928d98969593918f8c8b86828089847f8a88878583817e615c575e5a585f5d6260595b56544f4a514d4b525055534c4e496b67656e69646f6d6c6a6866632e272445423f1a21170b1407033b343148413e1d20160f1306023835322b28251e1b18100c0804373a302a2d2347443d0e0a12013639332f292c26224643403c1c191f150d091105008b86828089847f8a88878583817e7d7874727b76717c7a79777573709994908e97928d98969593918f8c514d4b544f4a555352504e4c496e69646b67656c6a6f6d666863615c575e5a585f5d6260595b5648413e3b3431201d16130f06022b28253835321b1e180c1008042e272445423f1a21170b1407032d2a2344473d373a300a120e012c2926224346403c3639332f191f1c1509110d05008b86828089847f8a88878583817e9994908e97928d98969593918f8c7d7874727b76717c7a79777573706e69646b67656c6a6f6d666863514d4b544f4a555352504e4c495e5a58615c5762605f5d5b59562b28253835321b1e180c10080448413e3b3431201d16130f060245423f2e2724211a17140b070344473d2d2a233a3730120a0e014346403c2c2926223936332f1f191c1511090d05009994908e97928d98969593918f8c7d7874727b76717c7a79777573708b86828089847f8a88878583817e5e5a58615c5762605f5d5b59566b67656e69646f6d6c6a686663544f4a514d4b525055534c4e4945423f2e2724211a17140b07033835322b28251e1b18100c08043b343148413e1d20160f1306023a373047443d2a2d230e120a013936332f4643403c292c26221c1f19150d110905009994908e97928d98969593918f8c8b86828089847f8a88878583817e7d7874727b76717c7a79777573706b67656e69646f6d6c6a6866635e5a58615c5762605f5d5b5956514d4b544f4a555352504e4c493835322b28251e1b18100c080445423f2e2724211a17140b070348413e3b3431201d16130f060247443d3a37302d2a23120e0a014643403c3936332f2c2926221f1c1915110d090500995152505455534f4a4d4b4c4e498b5e5f5d6162605c575a58595b567d7879777b7c7a767174727375706b6c6a6e6f6d69646765666863868785898a88847f828081837e949593979896928d908e8f918c1d20161a21171b1e18191c1f152a2d23272e24282b2526292c22373a30343b313538323336392f44473d41483e42453f4043463c0a0e1201060f1302070b1403080c100405090d1100995152505455534f4a4d4b4c4e497d7879777b7c7a767174727375708b5e5f5d6162605c575a58595b56868785898a88847f828081837e6b6c6a6e6f6d69646765666863979896949593908e928d918f8c2a2d23272e24282b2526292c221d20161a21171b1e18191c1f15343b31373a303835323633392f41483e44473d45423f4340463c060f13020a0e12010b0714030c08100409050d11008b5e5f5d6162605c575a58595b56995152505455534f4a4d4b4c4e497d7879777b7c7a767174727375706e6f6d6b6c6a67656964686663949593979896928d908e8f918c868785898a88847f828081837e1a21171d20161e1b181c191f15373a30343b313538323336392f2a2d23272e24282b2526292c2247443d42453f41483e4046433c0e0a1201070b1403060f130208100c04050d0911008b5e5f5d6162605c575a58595b567d7879777b7c7a76717472737570995152505455534f4a4d4b4c4e49949593979896928d908e8f918c6e6f6d6b6c6a67656964686663898a888687858280847f83817e373a30343b313538323336392f1a21171d20161e1b181c191f15272e242a2d232b282529262c2242453f47443d48413e4640433c070b14030e0a12010f06130210080c040d050911007d7879777b7c7a76717472737570995152505455534f4a4d4b4c4e498b5e5f5d6162605c575a58595b56898a888687858280847f83817e979896949593908e928d918f8c6b6c6a6e6f6d69646765666863272e242a2d232b282529262c22343b31373a303835323633392f1d20161a21171b1e18191c1f1548413e45423f44473d4346403c0f0613020b0714030a0e12010c100804090d0511007d7879777b7c7a767174727375708b5e5f5d6162605c575a58595b56995152505455534f4a4d4b4c4e49979896949593908e928d918f8c898a888687858280847f83817e6e6f6d6b6c6a67656964686663343b31373a303835323633392f272e242a2d232b282529262c221a21171d20161e1b181c191f1545423f48413e47443d4643403c0b0714030f0613020e0a1201100c08040d09051100995455535152504d4b4f4a4e4c497d6b6c6a6e6f6d696467656668638b868785898a88847f828081837e5e5f5d6162605c575a58595b567879777b7c7a76717472737570949593979896928d908e8f918c201d161b1e181a2117191f1c152d2a23282b25272e24262c292244473d41483e42453f4043463c373a30343b313538323336392f0a120e0106130f02080c1004070b14030509110d00995455535152504d4b4f4a4e4c498b868785898a88847f828081837e7d6b6c6a6e6f6d696467656668637879777b7c7a767174727375705e5f5d6162605c575a58595b56979896949593908e928d918f8c2d2a23282b25272e24262c2922201d161b1e181a2117191f1c1541483e44473d45423f4340463c343b31373a303835323633392f06130f020a120e010c0810040b0714030905110d00
  | 5 => 0x99544f4a514d4b525055534c4e498b615c575e5a585f5d6260595b567d7b767178747279777c7a7375706e69646b67656c6a6f6d66686389847f86828087858a8881837e97928d94908e959398968f918c2a2d23373a3044473d0a0e12011d2016343b3141483e060f13021a2117272e2442453f070b14031b1e18282b25353832080c1004191c1f1526292c223336392f4043463c05090d110099544f4a514d4b525055534c4e497d7b767178747279777c7a7375708b615c575e5a585f5d6260595b5689847f86828087858a8881837e6e69646b67656c6a6f6d66686394908e97928d98969593918f8c1d2016343b3141483e060f13022a2d23373a3044473d0a0e1201272e241a211745423f0b071403282b251b1e183835320c08100426292c22191c1f153633392f4340463c09050d11008b615c575e5a585f5d6260595b5699544f4a514d4b525055534c4e497d7b767178747279777c7a7375706b67656e69646f6d6c6a68666397928d94908e959398968f918c89847f86828087858a8881837e373a302a2d2347443d0e0a12011a2117272e2442453f070b14031d2016343b3141483e060f13021e1b18353832282b2508100c041c191f153336392f26292c224046433c050d0911008b615c575e5a585f5d6260595b567d7b767178747279777c7a73757099544f4a514d4b525055534c4e4997928d94908e959398968f918c6b67656e69646f6d6c6a68666386828089847f8a88878583817e1a2117272e2442453f070b1403373a302a2d2347443d0e0a1201343b311d201648413e0f0613023538321e1b182b282510080c043336392f1c191f1529262c224640433c0d050911007d7b767178747279777c7a73757099544f4a514d4b525055534c4e498b615c575e5a585f5d6260595b5686828089847f8a88878583817e94908e97928d98969593918f8c6e69646b67656c6a6f6d666863343b311d201648413e0f061302272e241a211745423f0b0714032a2d23373a3044473d0a0e12012b28253835321b1e180c10080429262c223633392f191c1f154346403c090d0511007d7b767178747279777c7a7375708b615c575e5a585f5d6260595b5699544f4a514d4b525055534c4e4994908e97928d98969593918f8c86828089847f8a88878583817e6b67656e69646f6d6c6a686663272e241a211745423f0b071403343b311d201648413e0f061302373a302a2d2347443d0e0a12013835322b28251e1b18100c08043633392f29262c221c191f154643403c0d0905110099514d4b544f4a555352504e4c497d6e69646b67656c6a6f6d6668638b89847f86828087858a8881837e615c575e5a585f5d6260595b567b767178747279777c7a73757097928d94908e959398968f918c2d2a2344473d373a300a120e01201d1641483e343b3106130f021b1e18282b25353832080c10041a2117272e2442453f070b1403191f1c15262c29224043463c3336392f0509110d0099514d4b544f4a555352504e4c498b89847f86828087858a8881837e7d6e69646b67656c6a6f6d6668637b767178747279777c7a737570615c575e5a585f5d6260595b5694908e97928d98969593918f8c201d1641483e343b3106130f022d2a2344473d373a300a120e01282b251b1e183835320c081004272e241a211745423f0b071403262c2922191f1c154340463c3633392f0905110d007d6e69646b67656c6a6f6d66686399514d4b544f4a555352504e4c498b89847f86828087858a8881837e5e5a58615c5762605f5d5b595697928d94908e959398968f918c7b767178747279777c7a73757044473d2d2a233a3730120a0e011b1e18282b25353832080c1004201d1641483e343b3106130f02211a1742453f272e2407140b031f191c154043463c262c29223339362f0511090d007d6e69646b67656c6a6f6d6668638b89847f86828087858a8881837e99514d4b544f4a555352504e4c4997928d94908e959398968f918c5e5a58615c5762605f5d5b59567874727b76717c7a79777573701b1e18282b25353832080c100444473d2d2a233a3730120a0e0141483e201d163b343113060f0242453f211a172e272414070b034043463c1f191c152c2629223933362f1105090d008b89847f86828087858a8881837e99514d4b544f4a555352504e4c497d6e69646b67656c6a6f6d6668637874727b76717c7a797775737094908e97928d98969593918f8c615c575e5a585f5d6260595b5641483e201d163b343113060f02282b251b1e183835320c0810042d2a2344473d373a300a120e012e272445423f1a21170b1407032c2629224340463c191f1c153639332f0911050d008b89847f86828087858a8881837e7d6e69646b67656c6a6f6d66686399514d4b544f4a555352504e4c4994908e97928d98969593918f8c7874727b76717c7a79777573705e5a58615c5762605f5d5b5956282b251b1e183835320c08100441483e201d163b343113060f0244473d2d2a233a3730120a0e0145423f2e2724211a17140b07034340463c2c2629221f191c153936332f1109050d008b5e5a58615c5762605f5d5b59567d6b67656e69646f6d6c6a6866639997928d94908e959398968f918c544f4a514d4b525055534c4e497b767178747279777c7a73757089847f86828087858a8881837e3a373047443d2a2d230e120a01211a1742453f272e2407140b031e1b18353832282b2508100c041d2016343b3141483e060f13021c1f19153339362f4046433c26292c22050d1109008b5e5a58615c5762605f5d5b59569997928d94908e959398968f918c7d6b67656e69646f6d6c6a6866637b767178747279777c7a737570544f4a514d4b525055534c4e4986828089847f8a88878583817e211a1742453f272e2407140b033a373047443d2a2d230e120a013538321e1b182b282510080c04343b311d201648413e0f0613023339362f1c1f19154640433c29262c220d051109007d6b67656e69646f6d6c6a6866638b5e5a58615c5762605f5d5b59569997928d94908e959398968f918c514d4b544f4a555352504e4c4989847f86828087858a8881837e7b767178747279777c7a73757047443d3a37302d2a23120e0a011e1b18353832282b2508100c04211a1742453f272e2407140b03201d1641483e343b3106130f021f1c19154046433c3339362f262c292205110d09007d6b67656e69646f6d6c6a6866639997928d94908e959398968f918c8b5e5a58615c5762605f5d5b595689847f86828087858a8881837e514d4b544f4a555352504e4c497874727b76717c7a79777573701e1b18353832282b2508100c0447443d3a37302d2a23120e0a0142453f211a172e272414070b0341483e201d163b343113060f024046433c1f1c19153933362f2c26292211050d0900
  | 6 => 0x7d676f66696c686e646b656a6d63994f524e4d554c514b544a5350498b828a81848783897f868085887e5c5f5b5a62595e586157605d5690988f929591978d948e93968c747c737679757b717872777a70283508413406422707402633052d3a12203b13212e141f2c391144370a1b380c1a450b19433609472a0e1e2b101d480f1c46290d3d23300118253204163e3102173f2403153c222f007d676f66696c686e646b656a6d638b828a81848783897f868085887e994f524e4d554c514b544a53504990988f929591978d948e93968c5c5f5b5a62595e586157605d56767975747c7378727b717a77702d3a12203b13212e141f2c3911283508413406422707402633051b380c44370a451a0b431936091e2b10472a0e481d0f461c290d182532043d2330013e1631023f1724033c15222f008b828a81848783897f868085887e994f524e4d554c514b544a5350497d676f66696c686e646b656a6d63767975747c7378727b717a777092959190988f948e978d96938c5a62595c5f5b61575e585d60561b380c44370a451a0b43193609203b132d3a122e21142c1f391141340628350827420726403305481d0f2b1e102a470e29461c0d3e16310225183204233d3001243f1703223c152f008b828a81848783897f868085887e7d676f66696c686e646b656a6d63994f524e4d554c514b544a53504992959190988f948e978d96938c767975747c7378727b717a77705c5f5b5a62595e586157605d56203b132d3a122e21142c1f39111b380c44370a451a0b43193609283508413406422707402633052b1e10481d0f472a0e46291c0d251832043e1631023d2330013f2417033c22152f008b5c5f5b5a62595e586157605d567d696c68676f666b656e646d6a639990988f929591978d948e93968c4d554c4f524e544a514b505349747c737679757b717872777a70828a81848783897f868085887e42270735280834410633402605472a0e1e2b101d480f1c46290d3a2d12212e14203b131f392c1137440a1a450b1b380c19364309303d2301173f24031832250416313e02152f3c22008b5c5f5b5a62595e586157605d569990988f929591978d948e93968c7d696c68676f666b656e646d6a63747c737679757b717872777a704d554c4f524e544a514b505349848783828a818680897f88857e472a0e1e2b101d480f1c46290d42270735280834410633402605212e143a2d123b2013391f2c111a450b37440a381b0c36194309173f2403303d23013218250431163e022f153c22007d696c68676f666b656e646d6a638b5c5f5b5a62595e586157605d569990988f929591978d948e93968c4f524e4d554c514b544a535049828a81848783897f868085887e747c737679757b717872777a70352808422707413406403326053a2d12212e14203b131f392c11472a0e1e2b101d480f1c46290d44370a1b380c1a450b194336093d30230118322504173f2403163e3102153c2f22007d696c68676f666b656e646d6a639990988f929591978d948e93968c8b5c5f5b5a62595e586157605d56828a81848783897f868085887e4f524e4d554c514b544a535049767975747c7378727b717a77703a2d12212e14203b131f392c11352808422707413406403326051e2b10472a0e481d0f461c290d1b380c44370a451a0b43193609183225043d3023013f1724033e1631023c152f22009990988f929591978d948e93968c8b5c5f5b5a62595e586157605d567d696c68676f666b656e646d6a63767975747c7378727b717a7770848783828a818680897f88857e4d554c4f524e544a514b5053491e2b10472a0e481d0f461c290d212e143a2d123b2013391f2c1142270735280834410633402605451a0b381b0c37440a364319093f17240332182504303d2301313e16022f3c1522009990988f929591978d948e93968c7d696c68676f666b656e646d6a638b5c5f5b5a62595e586157605d56848783828a818680897f88857e767975747c7378727b717a77704f524e4d554c514b544a535049212e143a2d123b2013391f2c111e2b10472a0e481d0f461c290d35280842270741340640332605381b0c451a0b44370a43361909321825043f1724033d3023013e3116023c2f1522007d767975747c7378727b717a77708b848783828a818680897f88857e9992959190988f948e978d96938c4d554c4f524e544a514b5053495a62595c5f5b61575e585d6056676f66696c686e646b656a6d63451a0b381b0c37440a36431909481d0f2b1e102a470e29461c0d3b20132e21142d3a122c391f1134410627420728350826334005313e1602243f17032532180423303d01222f3c15007d767975747c7378727b717a77709992959190988f948e978d96938c8b848783828a818680897f88857e5a62595c5f5b61575e585d60564d554c4f524e544a514b505349696c68676f666b656e646d6a63481d0f2b1e102a470e29461c0d451a0b381b0c37440a364319092e21143b20133a2d12392c1f1127420734410635280833264005243f1703313e16023225180430233d012f223c15008b848783828a818680897f88857e7d767975747c7378727b717a77709992959190988f948e978d96938c4f524e4d554c514b544a535049676f66696c686e646b656a6d635a62595c5f5b61575e585d6056381b0c451a0b44370a433619093b20132e21142d3a122c391f11481d0f2b1e102a470e29461c0d413406283508274207264033053e31160225321804243f1703233d3001223c2f15008b848783828a818680897f88857e9992959190988f948e978d96938c7d767975747c7378727b717a7770676f66696c686e646b656a6d634f524e4d554c514b544a5350495c5f5b5a62595e586157605d563b20132e21142d3a122c391f11381b0c451a0b44370a433619092b1e10481d0f472a0e46291c0d28350841340642270740263305253218043e3116023f2417033d2330013c222f15009992959190988f948e978d96938c7d767975747c7378727b717a77708b848783828a818680897f88857e5c5f5b5a62595e586157605d56696c68676f666b656e646d6a634d554c4f524e544a514b5053492b1e10481d0f472a0e46291c0d2e21143b20133a2d12392c1f11451a0b381b0c37440a36431909422707352808344106334026053f24170332251804313e1602303d23012f3c2215009992959190988f948e978d96938c8b848783828a818680897f88857e7d767975747c7378727b717a7770696c68676f666b656e646d6a635c5f5b5a62595e586157605d564f524e4d554c514b544a5350492e21143b20133a2d12392c1f112b1e10481d0f472a0e46291c0d381b0c451a0b44370a4336190935280842270741340640332605322518043f2417033e3116023d3023013c2f221500
  | 7 => 0x9992978d90948e988f959193968c8b5a5e585c61575f5b6259605d567d676b65696e646c686f666d6a63747872767b7179757c737a777082868084897f87838a8188857e4f544a4d514b554c524e505349212e14422707451a0b3f1724031e2b10352808381b0c32182504472a0e3a2d1237440a303d2301481d0f3b2013344106313e1602461c290d391f2c1133402605364319092f3c1522009992978d90948e988f959193968c7d676b65696e646c686f666d6a638b5a5e585c61575f5b6259605d5682868084897f87838a8188857e747872767b7179757c737a77704d514b4f544a524e554c5350491e2b10352808381b0c32182504212e14422707451a0b3f1724033a2d12472a0e44370a3d3023013b2013481d0f4134063e311602391f2c11461c290d40332605433619093c2f1522007d747872767b7179757c737a77708b82868084897f87838a8188857e9990948e92978d9591988f96938c4f544a4d514b554c524e5053495c61575a5e5862595f5b5d6056696e64676b656f666c686a6d63481d0f3b2013344106313e1602451a0b2e2114274207243f1703381b0c2b1e102835082532180437440a2a470e2d3a1223303d013643190929461c0d2c391f1126334005222f3c15007d747872767b7179757c737a77709990948e92978d9591988f96938c8b82868084897f87838a8188857e5c61575a5e5862595f5b5d60564f544a4d514b554c524e505349676b65696e646c686f666d6a63451a0b2e2114274207243f1703481d0f3b2013344106313e16022b1e10381b0c352808322518042a470e37440a3a2d1230233d0129461c0d36431909392c1f11332640052f223c15008b82868084897f87838a8188857e7d747872767b7179757c737a77709990948e92978d9591988f96938c4d514b4f544a524e554c535049696e64676b656f666c686a6d635c61575a5e5862595f5b5d60563b2013481d0f4134063e311602381b0c2b1e1028350825321804451a0b2e2114274207243f170344370a2d3a122a470e233d3001433619092c391f1129461c0d26403305223c2f15008b82868084897f87838a8188857e9990948e92978d9591988f96938c7d747872767b7179757c737a7770696e64676b656f666c686a6d634d514b4f544a524e554c5350495a5e585c61575f5b6259605d56381b0c2b1e10283508253218043b2013481d0f4134063e3116022e2114451a0b4227073f2417032d3a1244370a472a0e3d2330012c391f114336190946291c0d402633053c222f15009990948e92978d9591988f96938c7d747872767b7179757c737a77708b82868084897f87838a8188857e5a5e585c61575f5b6259605d56676b65696e646c686f666d6a634f544a4d514b554c524e5053492e2114451a0b4227073f2417032b1e10381b0c35280832251804481d0f3b2013344106313e1602472a0e3a2d1237440a303d230146291c0d392c1f1136431909334026052f3c2215009990948e92978d9591988f96938c8b82868084897f87838a8188857e7d747872767b7179757c737a7770676b65696e646c686f666d6a635a5e585c61575f5b6259605d564d514b4f544a524e554c5350492b1e10381b0c352808322518042e2114451a0b4227073f2417033b2013481d0f4134063e3116023a2d12472a0e44370a3d302301392c1f1146291c0d43361909403326053c2f221500994d554c4f524e544a514b5053498b5a62595c5f5b61575e585d60567d747c737679757b717872777a70676f66696c686e646b656a6d63828a81848783897f868085887e90988f929591978d948e93968c3441062742072835082633400537440a1a450b1b380c193643092a470e1d480f1e2b101c29460d2d3a12203b13212e141f2c391123303d0116313e0217243f031825320415222f3c00994d554c4f524e544a514b5053497d747c737679757b717872777a708b5a62595c5f5b61575e585d6056828a81848783897f868085887e676f66696c686e646b656a6d6392959190988f948e978d96938c37440a1a450b1b380c19364309344106274207283508263340051d480f2a470e2b1e10291c460d203b132d3a122e21142c1f391116313e0223303d0124173f032518320422152f3c008b5a62595c5f5b61575e585d6056994d554c4f524e544a514b5053497d747c737679757b717872777a70696c68676f666b656e646d6a6390988f929591978d948e93968c828a81848783897f868085887e274207344106352808332640052a470e1d480f1e2b101c29460d37440a1a450b1b380c193643093a2d12212e14203b131f392c1130233d0117243f0316313e0218322504152f223c008b5a62595c5f5b61575e585d60567d747c737679757b717872777a70994d554c4f524e544a514b50534990988f929591978d948e93968c696c68676f666b656e646d6a63848783828a818680897f88857e2a470e1d480f1e2b101c29460d274207344106352808332640051a450b37440a381b0c36194309212e143a2d123b2013391f2c1117243f0330233d0131163e02321825042f15223c007d747c737679757b717872777a70994d554c4f524e544a514b5053498b5a62595c5f5b61575e585d6056848783828a818680897f88857e92959190988f948e978d96938c676f66696c686e646b656a6d631a450b37440a381b0c361943091d480f2a470e2b1e10291c460d344106274207283508263340053b20132e21142d3a122c391f1131163e0224173f0323303d0125321804222f153c007d747c737679757b717872777a708b5a62595c5f5b61575e585d6056994d554c4f524e544a514b50534992959190988f948e978d96938c848783828a818680897f88857e696c68676f666b656e646d6a631d480f2a470e2b1e10291c460d1a450b37440a381b0c36194309274207344106352808332640052e21143b20133a2d12392c1f1124173f0331163e0230233d01322518042f22153c00994f524e4d554c514b544a5350497d676f66696c686e646b656a6d638b828a81848783897f868085887e5a62595c5f5b61575e585d6056747c737679757b717872777a7090988f929591978d948e93968c4134062835082742072640330544370a1b380c1a450b194336092d3a12203b13212e141f2c39112a470e1d480f1e2b101c29460d233d3001163e31021825320417243f0315223c2f00994f524e4d554c514b544a5350498b828a81848783897f868085887e7d676f66696c686e646b656a6d63747c737679757b717872777a705a62595c5f5b61575e585d605692959190988f948e978d96938c44370a1b380c1a450b1943360941340628350827420726403305203b132d3a122e21142c1f39111d480f2a470e2b1e10291c460d163e3102233d30012518320424173f0322153c2f00
  | 8 => 0x994f544a4d514b554c524e5053498b5c61575a5e5862595f5b5d60567d767b717478727c737975777a70696e64676b656f666c686a6d6384897f8286808a81878385887e92978d90948e988f959193968c37440a2a470e2d3a1223303d013441061d480f203b1316313e022742071a450b212e1417243f032835081b380c1e2b101825320426334005193643091c29460d1f2c391115222f3c00994f544a4d514b554c524e5053497d767b717478727c737975777a708b5c61575a5e5862595f5b5d605684897f8286808a81878385887e696e64676b656f666c686a6d6390948e92978d9591988f96938c3441061d480f203b1316313e0237440a2a470e2d3a1223303d011a450b2742072e211424173f031b380c2835082b1e10251832041936430926334005291c460d2c1f391122152f3c008b5c61575a5e5862595f5b5d6056994f544a4d514b554c524e5053497d767b717478727c737975777a70676b65696e646c686f666d6a6392978d90948e988f959193968c84897f8286808a81878385887e2a470e37440a3a2d1230233d012742071a450b212e1417243f033441061d480f203b1316313e023528081e2b101b380c18322504332640051c29460d193643091f392c11152f223c008b5c61575a5e5862595f5b5d60567d767b717478727c737975777a70994f544a4d514b554c524e50534992978d90948e988f959193968c676b65696e646c686f666d6a6382868084897f87838a8188857e2742071a450b212e1417243f032a470e37440a3a2d1230233d011d480f3441063b201331163e021e2b10352808381b0c321825041c29460d3326400536194309391f2c112f15223c007d767b717478727c737975777a70994f544a4d514b554c524e5053498b5c61575a5e5862595f5b5d605682868084897f87838a8188857e90948e92978d9591988f96938c696e64676b656f666c686a6d631d480f3441063b201331163e021a450b2742072e211424173f0337440a2a470e2d3a1223303d01381b0c2b1e102835082532180436194309291c460d263340052c391f11222f153c007d767b717478727c737975777a708b5c61575a5e5862595f5b5d6056994f544a4d514b554c524e50534990948e92978d9591988f96938c82868084897f87838a8188857e676b65696e646c686f666d6a631a450b2742072e211424173f031d480f3441063b201331163e022a470e37440a3a2d1230233d012b1e10381b0c35280832251804291c460d3619430933264005392c1f112f22153c00994d514b4f544a524e554c5350497d696e64676b656f666c686a6d638b84897f8286808a81878385887e5c61575a5e5862595f5b5d6056767b717478727c737975777a7092978d90948e988f959193968c44370a2d3a122a470e233d3001413406203b131d480f163e31022835081b380c1e2b10182532042742071a450b212e1417243f0326403305194336091f2c39111c29460d15223c2f00994d514b4f544a524e554c5350498b84897f8286808a81878385887e7d696e64676b656f666c686a6d63767b717478727c737975777a705c61575a5e5862595f5b5d605690948e92978d9591988f96938c413406203b131d480f163e310244370a2d3a122a470e233d30011b380c2835082b1e10251832041a450b2742072e211424173f0319433609264033052c1f3911291c460d22153c2f007d696e64676b656f666c686a6d63994d514b4f544a524e554c5350498b84897f8286808a81878385887e5a5e585c61575f5b6259605d5692978d90948e988f959193968c767b717478727c737975777a702d3a1244370a472a0e3d2330012835081b380c1e2b1018253204413406203b131d480f163e3102422707212e141a450b173f2403402633051f2c3911194336091c46290d153c222f007d696e64676b656f666c686a6d638b84897f8286808a81878385887e994d514b4f544a524e554c53504992978d90948e988f959193968c5a5e585c61575f5b6259605d56747872767b7179757c737a77702835081b380c1e2b10182532042d3a1244370a472a0e3d233001203b13413406481d0f3e163102212e14422707451a0b3f1724031f2c39114026330543193609461c290d3c15222f008b84897f8286808a81878385887e994d514b4f544a524e554c5350497d696e64676b656f666c686a6d63747872767b7179757c737a777090948e92978d9591988f96938c5c61575a5e5862595f5b5d6056203b13413406481d0f3e1631021b380c2835082b1e102518320444370a2d3a122a470e233d3001451a0b2e2114274207243f1703431936092c1f39112640330529461c0d223c152f008b84897f8286808a81878385887e7d696e64676b656f666c686a6d63994d514b4f544a524e554c53504990948e92978d9591988f96938c747872767b7179757c737a77705a5e585c61575f5b6259605d561b380c2835082b1e1025183204203b13413406481d0f3e1631022d3a1244370a472a0e3d2330012e2114451a0b4227073f2417032c1f3911431936094026330546291c0d3c22152f008b5a5e585c61575f5b6259605d567d676b65696e646c686f666d6a639992978d90948e988f959193968c4f544a4d514b554c524e505349767b717478727c737975777a7084897f8286808a81878385887e472a0e3a2d1237440a303d2301422707212e141a450b173f24033528081e2b101b380c183225043441061d480f203b1316313e02334026051c46290d1f392c1119364309152f3c22008b5a5e585c61575f5b6259605d569992978d90948e988f959193968c7d676b65696e646c686f666d6a63767b717478727c737975777a704f544a4d514b554c524e50534982868084897f87838a8188857e422707212e141a450b173f2403472a0e3a2d1237440a303d23011e2b10352808381b0c321825041d480f3441063b201331163e021c46290d33402605391f2c11361943092f153c22007d676b65696e646c686f666d6a638b5a5e585c61575f5b6259605d569992978d90948e988f959193968c4d514b4f544a524e554c53504984897f8286808a81878385887e767b717478727c737975777a703a2d12472a0e44370a3d3023013528081e2b101b380c18322504422707212e141a450b173f2403413406203b131d480f163e3102403326051f392c111c46290d19433609153c2f22007d676b65696e646c686f666d6a639992978d90948e988f959193968c8b5a5e585c61575f5b6259605d5684897f8286808a81878385887e4d514b4f544a524e554c535049747872767b7179757c737a77703528081e2b101b380c183225043a2d12472a0e44370a3d302301212e14422707451a0b3f172403203b13413406481d0f3e1631021f392c1140332605461c290d431936093c152f2200
  | _ => 0

private def imageAt (c p : Nat) : Nat :=
  if c < 154 then (imageBlock (p / 16) >>> (8 * (154 * (p % 16) + c))) &&& 255 else 0

private def valueAt (t : Bool) (n c : Nat) : Nat :=
  supportAt c ||| if t && n == 0 then 224 else 0

private def columnRank (c : Nat) : Nat := if c = 0 then 255 else c

private def fitsChoice (t : Bool) (n c prev bits : Nat) (ps : List Nat) : Bool :=
  (if n == 0 && t then supportAt c &&& 224 == 0
    else (n ≤ (if t then 1 else 0) || columnRank prev ≤ columnRank c)) &&
  (wordAt c &&& bits == 0) &&
  ps.all (fun p => columnRank c ≤ columnRank (imageAt c p))

private def lookup (t : Bool) (cs : List Nat) : Bool :=
  routes.any fun (b, ds, _, _) =>
    t == b && ds == (cs ++ List.replicate (4-cs.length) 0)

private def saturatedWords (cs : List (Nat × Nat)) (bits : Nat) : Bool :=
  (List.range 18).all fun j =>
    bits.testBit j || cs.all (fun (_,s) => s == 0 || s &&& edges[j]?.getD 0 != 0)

private def stateStep (t : Bool) (cs : List (Nat × Nat)) (bits covered prev : Nat)
    (ps : List Nat) (c : Nat) : List (Nat × Nat) × Nat × Nat × Nat × List Nat :=
  let s := valueAt t cs.length c
  (cs ++ [(c,s)], bits ||| wordAt c, covered ||| s,c, ps.filter (fun p => imageAt c p == c))

private def firstCols (t : Bool) : List Nat :=
  (List.range orbitBytes.length).filter (fun c => fitsChoice t 0 c 0 0 (List.range 144))

private theorem lookup_exists {t : Bool} {cs : List Nat} (h : lookup t cs = true) :
    ∃ w r, (t, cs ++ List.replicate (4-cs.length) 0, w, r) ∈ routes := by
  obtain ⟨⟨b,ds,w,r⟩,hm,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨w,r,hm⟩


private def ordData : Nat := 0x80000000000000000000000000000000000000700000000000000000000000000000000000001e00000000000000000000000000000000000007c0000000000000000000000000000000000001f80000000000000000000000000000000000007f0000000000000000000000000000000000001fe0000000000000000000000000000000000007fc000000000000000000000000000000000001ff8000000000000000000000000000000000007ff000000000000000000000000000000000001ffe000000000000000000000000000000000007ffc00000000000000000000000000000000001fff800000000000000000000000000000000007fff00000000000000000000000000000000001fffe00000000000000000000000000000000007fffc0000000000000000000000000000000001ffff80000000000000000000000000000000007ffff0000000000000000000000000000000001ffffe0000000000000000000000000000000007ffffc000000000000000000000000000000001fffff8000000000000000000000000000000007fffff000000000000000000000000000000001fffffe000000000000000000000000000000007fffffc00000000000000000000000000000001ffffff800000000000000000000000000000007ffffff00000000000000000000000000000001ffffffe00000000000000000000000000000007ffffffc0000000000000000000000000000001fffffff80000000000000000000000000000007fffffff0000000000000000000000000000001fffffffe0000000000000000000000000000007fffffffc000000000000000000000000000001ffffffff8000000000000000000000000000007ffffffff000000000000000000000000000001ffffffffe000000000000000000000000000007ffffffffc00000000000000000000000000001fffffffff800000000000000000000000000007fffffffff00000000000000000000000000001fffffffffe00000000000000000000000000007fffffffffc0000000000000000000000000001ffffffffff80000000000000000000000000007ffffffffff0000000000000000000000000001ffffffffffe0000000000000000000000000007ffffffffffc000000000000000000000000001fffffffffff8000000000000000000000000007fffffffffff000000000000000000000000001fffffffffffe000000000000000000000000007fffffffffffc00000000000000000000000001ffffffffffff800000000000000000000000007ffffffffffff00000000000000000000000001ffffffffffffe00000000000000000000000007ffffffffffffc0000000000000000000000001fffffffffffff80000000000000000000000007fffffffffffff0000000000000000000000001fffffffffffffe0000000000000000000000007fffffffffffffc000000000000000000000001ffffffffffffff8000000000000000000000007ffffffffffffff000000000000000000000001ffffffffffffffe000000000000000000000007ffffffffffffffc00000000000000000000001fffffffffffffff800000000000000000000007fffffffffffffff00000000000000000000001fffffffffffffffe00000000000000000000007fffffffffffffffc0000000000000000000001ffffffffffffffff80000000000000000000007ffffffffffffffff0000000000000000000001ffffffffffffffffe0000000000000000000007ffffffffffffffffc000000000000000000001fffffffffffffffff8000000000000000000007fffffffffffffffff000000000000000000001fffffffffffffffffe000000000000000000007fffffffffffffffffc00000000000000000001ffffffffffffffffff800000000000000000007ffffffffffffffffff00000000000000000001ffffffffffffffffffe00000000000000000007ffffffffffffffffffc0000000000000000001fffffffffffffffffff80000000000000000007fffffffffffffffffff0000000000000000001fffffffffffffffffffe0000000000000000007fffffffffffffffffffc000000000000000001ffffffffffffffffffff8000000000000000007ffffffffffffffffffff000000000000000001ffffffffffffffffffffe000000000000000007ffffffffffffffffffffc00000000000000001fffffffffffffffffffff800000000000000007fffffffffffffffffffff00000000000000001fffffffffffffffffffffe00000000000000007fffffffffffffffffffffc0000000000000001ffffffffffffffffffffff80000000000000007ffffffffffffffffffffff0000000000000001ffffffffffffffffffffffe0000000000000007ffffffffffffffffffffffc000000000000001fffffffffffffffffffffff8000000000000007fffffffffffffffffffffff000000000000001fffffffffffffffffffffffe000000000000007fffffffffffffffffffffffc00000000000001ffffffffffffffffffffffff800000000000007ffffffffffffffffffffffff00000000000001ffffffffffffffffffffffffe00000000000007ffffffffffffffffffffffffc0000000000001fffffffffffffffffffffffff80000000000007fffffffffffffffffffffffff0000000000001fffffffffffffffffffffffffe0000000000007fffffffffffffffffffffffffc000000000001ffffffffffffffffffffffffff8000000000007ffffffffffffffffffffffffff000000000001ffffffffffffffffffffffffffe000000000007ffffffffffffffffffffffffffc00000000001fffffffffffffffffffffffffff800000000007fffffffffffffffffffffffffff00000000001fffffffffffffffffffffffffffe00000000007fffffffffffffffffffffffffffc0000000001ffffffffffffffffffffffffffff80000000007ffffffffffffffffffffffffffff0000000001ffffffffffffffffffffffffffffe0000000007ffffffffffffffffffffffffffffc000000001fffffffffffffffffffffffffffff8000000007fffffffffffffffffffffffffffff000000001fffffffffffffffffffffffffffffe000000007fffffffffffffffffffffffffffffc00000001ffffffffffffffffffffffffffffff800000007ffffffffffffffffffffffffffffff00000001ffffffffffffffffffffffffffffffe00000007ffffffffffffffffffffffffffffffc0000001fffffffffffffffffffffffffffffff80000007fffffffffffffffffffffffffffffff0000001fffffffffffffffffffffffffffffffe0000007fffffffffffffffffffffffffffffffc000001ffffffffffffffffffffffffffffffff8000007ffffffffffffffffffffffffffffffff000001ffffffffffffffffffffffffffffffffe000007ffffffffffffffffffffffffffffffffc00001fffffffffffffffffffffffffffffffff800007fffffffffffffffffffffffffffffffff00001fffffffffffffffffffffffffffffffffe00007fffffffffffffffffffffffffffffffffc0001ffffffffffffffffffffffffffffffffff80007ffffffffffffffffffffffffffffffffff0001ffffffffffffffffffffffffffffffffffe0007ffffffffffffffffffffffffffffffffffc001fffffffffffffffffffffffffffffffffff8007fffffffffffffffffffffffffffffffffff001fffffffffffffffffffffffffffffffffffe007fffffffffffffffffffffffffffffffffffc01ffffffffffffffffffffffffffffffffffff807ffffffffffffffffffffffffffffffffffff01ffffffffffffffffffffffffffffffffffffe07ffffffffffffffffffffffffffffffffffffc1fffffffffffffffffffffffffffffffffffff87fffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000001
private def tripleData : Nat := 0x200180060010008004002000000000000000001
private def canonData : Nat := 0x8002000a57d2bfffffff840924c926cb7777ffe0000002000fffffffffe10249125096ddddfff0002000a57c2ffffffffa409205926db777fffc0000002000fffffffffe1024a12d296ddddfff00020008003fffffffffa0092059669b777f7fc0008002000fffffffffe0024a12daa4dddddff8000000fffc001ffffff808224c926cb3777ffe000a57e000fffa57fffe02489325296ddddfff0002000fffc001ffffff8100205926d9377fffc000a57e000fff85ffffe0005a52d2b6ddfdfff00020008003fffffffff8100005b669b777f7fc0000002000fffffffffe0005252dab4ddfddff0000000fffc001ffffff8082049126cb377fffc000fffe000fff8003ffe02493209296d5ddfff0002000fffc001ffffff8900049126db377fffc000fffe000fff8003ffe00013429296d5fdfffa57e0008003ffffff4af812009136e9b777f7fe95f0002000ffffffc2fe0001246dbb6ddffdff000217ffffc00095ffffc09204926cdb777fffc000fffffff0000003ffe02491209b36ddddfff0000000fffc001ffffff8800049224db777fffc000fffe17f4af8003ffe00093649b36ddfdfff85fc000fffc001fff4af892049126cdb777fffe17f85fe17f0bf85fc2fe00012449b36ddfffff8002000a55d2afffffff800924c926db777777e0000002000fffffffffe10249325296ddddddf0002000a55c2afffffff8009205926db777777c0000002000fffffffffe9024a52d2b6ddddddf00020008003fffffffff840920596edb777777c0008002000fffffffffe9024a52dbb6ddddddf8000000fffc001ffffff809224c926cb777777e000a55e000fffa55fffe0248132d296ddddddf0002000fffc001ffffff8121205926db777777c000a55e000fff855fffe0001252d296ddddddf00020008003fffffffff812120592e9b777777c0000002000fffffffffe0001a52dba6ddddddf0000000fffc001ffffff8092049926cb777777c000fffe000fff8003ffe0248162d296ddddddf0002000fffc001ffffff8020049126c9777777c000fffe000fff8003ffe0001360d296ddddddfa55e0008003ffffff4ab892049126e93777777e9570002000ffffffc2ae00012449ba4ddddddf0002157fffc000957fff809204926cdb777777c000fffffff0000003fff02493649b36ddddddf0000000fffc001ffffff892204926cdb777777c000fffe1574ab8003ffe00013609b36ddddddf855c000fffc001fff4ab892049126cdb777777e157855e1570ab855c2ae00012449b36ddddddf800200081fc0ffffffff81802e01701f87ffffe0000002000fffffffffe0200b821c3ae1fffff000200081fc4ffffffff81800e03f01f87ffffc0000002000fffffffffe06043871c3ce1fffff00020008003fffffffff81800e0bf0ff07ffffc0008002000fffffffffe06043875c3fc1fffff8000000fffc001ffffff84007401705f87ffffe00081fe000fff81ffffe1001f001c3ae1fffff0002000fffc001ffffffa0000c03f09f87ffffc00081fe000fff89ffffe000e3071c3ce1fffff00020008003fffffffffa0000c03f0fd07ffffc0000002000fffffffffe000e307dc3fc1fffff0000000fffc001ffffff8c007003e05f87ffffc000fffe000fff8003ffe1001c07183ae1fffff0002000fffc001ffffff80002003a01f87ffffc000fffe000fff8003ffe000f807183ee1fffff81fe0008003ffffff03f8000001fe0ff07ffffe07f0002000ffffffc4fe000e007f83fc1fffff000227ffffc00007ffff8800700380ff87ffffc000fffffff0000003ffe2009c07803fe1fffff0000000fffc001ffffffc000401380ff87ffffc000fffe27f03f8003ffe000f007803fe1fffff89fc000fffc001fff03f8000001f80ff87ffffe27f89fe27f13f89fc4fe000e007e03fe1fffff80020008f5c7afffffff8000001ffffff93377e0000002000fffffffffe0000007fffffe445df00020008f5db2fffffff80012de96ffff91377c0000002000fffffffffe00000025bfffe455df00020008003fffffffff80012de000fff91377c0008002000fffffffffe0000000003ffe455df8000000fffc001ffffff8000001ffffff83337e0008f5e000fff8f5fffe0000007fffffe8d5df0002000fffc001ffffff8003ffe12ffff81337c0008f5e000fffb65fffe96f0000dbfffe155df00020008003fffffffff8003ffe000fff81377c0000002000fffffffffe96f0000003ffe155df0000000fffc001ffffff800025fffffff82337c000fffe000fff8003ffe0000007fffffe8955f0002000fffc001ffffff8003fffffffff82337c000fffe000fff8003ffe12f0007fffffe1155f8f5e0008003ffffff1eb8003ffe000fffc4777e3d70002000ffffffdb2e36f1b78003ffe11ddf0002d97fffc0003d7fff80024dffff4b7a2677c000fffffff0000003ffe0000007ffd2de899df0000000fffc001ffffff8003ffffff09782277c000fffed971eb8003fff26f0007ffc6de199dfb65c000fffc001fff1eb8003fff26f937c4677ed97b65ed976cbb65db2e26f13789bc4de119df8002000c9ee4f7ffffff80c03e01f07f87fff9e0000002000fffffffffe07003801c3fe1fffe70002000c9ec4ffffffff81c00e03f0ff87fffbc0000002000fffffffffe07003871c3fe1fffe700020008003fffffffff81c00e03f0ff87fffac0008002000fffffffffe07003871c3fe1fffe38000000fffc001ffffff80007e03f01f87fff9e000c9ee000fffc9efffe1801d831c3be1fffe70002000fffc001ffffff80000e03f01f87fffbc000c9ee000fff89ffffe000e3871c3fe1ffff700020008003fffffffff80000e03f0ff87fffac0000002000fffffffffe000e3871c3fe1ffff30000000fffc001ffffff80007003f01f87fffbc000fffe000fff8003ffe3801c071c38e1fffe70002000fffc001ffffff80007003f01f87fffbc000fffe000fff8003ffe000e0071c38e1ffff7c9ee0008003ffffff93db001801fb0fd87fffaf27b0002000ffffffc4fe000e007fc3fe1ffffb000227ffffc00127bfff8e00701f80ff87fffbc000fffffff0000003ffe3801c07e03fe1fffe70000000fffc001ffffff8000700380ff87fffbc000fffe27f93d8003ffe000fc07e03fe1ffff789fc000fffc001fff93df003801f80ff87fffbe27f89fe27f13f89fc4fe000e007e03fe1fffff80020008e6c737ffffff8000001ffffff807f9e0000002000fffffffffe0000007fffffe01fe700020008e6ffffffffff80003ee1f7fff83bfbc0000002000fffffffffe00000001cfffe007e700020008003fffffffff80000e6000fff8187ac0008002000fffffffffe0000000003ffe001e38000000fffc001ffffff8000001ffffff807f9e0008e6e000fff8e6fffe0000007fffffe01fe70002000fffc001ffffff8003ffe3f7fff87bfbc0008e6e000fffffffffe1f700031efffee17f700020008003fffffffff8003ffe000fff8787ac0000002000fffffffffe0730000003ffe601f30000000fffc001ffffff80007efffffff83ffbc000fffe000fff8003ffe0000007fffffe01fe70002000fffc001ffffff8003fffffffff87ffbc000fffe000fff8003ffe3f70007fffffee1ff78e6e0008003ffffff1cd8003ffe000fff8787ae39b0002000fffffffffec7b63d8003fff761fb0003ffffffc00039bfff800076ffff0fb83fbbc000fffffff0000003ffe0000007ffc0e601e670000000fffc001ffffff8003ffffff1fb87fbbc000fffffff1cd8003ffe3b70007ffd8f6e1f77fffc000fffc001fff1cd8003ffe3b71db87bbbfffffffffffffffffffffffffffffffffffffff
private def avoidData : Nat := 0x3fffffffffffff0007fffffffffffffffffc000bf9efe7e3ff1ffffff8ffc78003fffffe1f00037bddef78ffc7ffffdbf6dfa000fffeeeff4000fffffffe3ff1fffffffffff8003ffffffff0003c7ff1fdfcefe7ffff1ff8fffff0007f87fc000f1ffc7fbdedef7ffefdb7edfffc00177fbb0003c7ff1fffffffffffffffffffff0007ffffc000def77bd7f3bf9ffff47da3edbf7f1fba1fd0003ffffffdfcefe7ffff1ff8ffffffc7ff87fc000bf9efe7bdedef7ffef8b7c5fe3edfb77e1b0002fe7bf9fffffffffffe3ff1ff8fffffff87c000fffffffbdedef7ffefdb7edfffedfb77fbb00037bddef7fffffffffdbf6dfb6fdfffeeeff4000ffffffffffffffffffffffffffffffffffffffc000ffffffe000fffffffffffffffffffffefe70002fe71ffffff8fff8f0007e3ffffffe1fdef4000def47fffffe3fdbf40016fdfffeeeff7fff0003fff1ffffff8fffff0007ffffffffffff1fc000f1ffb3ffff7f38ffffffc7f000787fffc7f0003c7ff75fffef7bdb7fffbf6c000ff777f1fc000f1fffffffffffffffffffff0007fffff7bd00037bdecffffdfce2fdb7ed1f78ffa1bfdfffc000ffffb3ffff7f38ffffffc7fe3ff87ffefe70002fe7f75fffef7bd87fc7be2dfb6ff617bf9c000bf9fffffffffffe3ff1ff8fffffff87ffff0003ffff75fffef7bdb7fffbf6dfb6ff777def4000def7fffffffffdbf6dfb6fdfffeeeff7fff0003ffffffffffffffffffffffffffffffffffffff0000001ffffffffffffffffffffffffefe7bf9c000fff8ffc7fe000fc7fe3ffffffe1fdef77bd0003ffe3ff1ff8002dfb6fdfffeeeff7ffffffc000fff8ffc7fe000ffffffffffffffff1ffc7f0003fffd9fecffffc7fe3ff00007ffffc7ff1fc000ffffbafdd7fffedbf6dc001eeeeff1ffc7f0003fffffffffffffffffff0007fffff7bddef4000ffff67fb3f6fd17e8bf47fe1bbfdfffffff0003fffd9fecffffc7fe3ff1ff87fffefe7bf9c000ffffbafdd7f8fec3f61fb6feee0fbf9efe70003ffffffffffe3ff1ff8fffffff87fffffffc000ffffbafdd7fffedbf6dfb6feeeefdef77bd0003fffffffffdbf6dfb6fdfffeeeff7ffffffc000fffffffffffffffffffffffffffff67e3ff7ffc000fe7e3ff1fc001ffffc7ff87ffeeb8ffdfff0005ef78fefdb0007ffedfb77fbbfffe3ff7ffc001fffe3ffffc001fffffffffffe3fff67dfff00071fdfce3fffff80038ffe1fff8fffeeb7ffc001c7fbdef6dfffe0007edbfddde3fffffdfff00071fffffffffff8003fffffffffbafd9f7ffc0017bd7f38f6dfb7c7fa3ed87eefffff67dfff0007ffdfce3ffffff1ff8ffe1ffff67feeb7ffc000fe7bdef0df8fefdb7c5bf85dfd9ffffdfff0003f9ffffc7fe3ffffff1ffe1ffffffeeb7ffc001fffbdef6dfffefdb7edbfdddfeebfffdfff0005ef7ffefdb7edfffedfb77fbbfffffff7ffc001fffffffffffffffffffffffffd9f7ffe3ff7f380007fe000e3ffffff1ffe1fffbadfff8ffef7a0001ff8001fb7fffb7eddfeeffff7ffe3fffff80007fe000fffffffffffffff8ffdffff67f8fe000ecffffc7fe0001ff87fffe3ff7fffeebe3f8003dd7fffedb8003b6feeeef8ffdfffffff8fe000fffffffffe000fffffffffeeb7fffd9fbde8003b3efdb1ed8ffc5fa17fbbfffdffff67fffe000ecffffc7fe3ff1ff87ffffd9f7fffeeb7f38003dd7c7fe1bf6dfb0fee0eff67dffffffdfce000ffff1ff8ffffffc7ff87fffff7fffeebfff8003dd7fffedbf6dfb6feeeeffbadffffffef7a000fffbf6dfb7fffb7eddfeeffff7fffffffff8003fffffffffffffffffffff7fffd9f8fffb3e3ff0000003fffc7fe3ff87ffdffffbae3fff758ffc000000fffbf6dfb6ff7777ffffff8fffffe3ff0000003ffffffffffffffdfff8fffd9f1fff67c001fff0000ffc7fe1ffff7ffe3fffbac7ffeeb0007ffc001db7edbfbbbbdfff8ffffff1fffffc001fff0007fffffffffff7fffeebf67fdd7d9f00076dc7fe3db1ed87ddddfffffffd9fffff67c001fff1ff8ffc7fe1ffff7fffd9ffbafb3feeb0000fffb6fc37e1bf83bbdffff67ffffecffffc0003ffffff1ff8ffe1fff7fffffffbaffffeeb0007fffb6fdb7edbfbbbbdffffbafffff75fffc001db7fffbf6dfb6ff7777ffffffffffffffff0007ffffffffffffffffffeebf67e3fface8ef47ce0007edf1fe8fb61fbbdef759d8ef7b3e3ff1f38002dfb47de3fe86ff7ffff67e3ffecf8ffc7ce000ffff1ff8ffe1ffff67feeb8ffddc63e71de80038fefdb7c5bf85df59ddef63bd7f38f9c7fe000a3edbf7f1fba1fdf67ffff8ffdfce3e71ff80038ffffffc7ff87fefe7bb8e3e7f758ffc77a000fc7be2dfb6ff617bb8efe78f9ef7a3bd1ff8001f17f8fb7eddf86efe7bf9e3e7fff8ffc7fe000fc7fe3ffffffe1fffffeeb8fffdd63ff1de8003ffefdb7edbfdddfeebfffe3ffbde8ef47fe0007edfffedfb77fbbdef77bd8ef7ffe3ff1ff8002dfb6fdfffeeeff7ffffffe3fffff8ffc7fe000ffffffffffffffffbae3fff67c77b59de0fbf6c0003ff17e85feef7bd8ef759d1fff67f83f6fd0000bf47fe1bbfdfffe3fff67c7ffd9fe0ffffc0003ff1ff87ffffd9f8fffeeb1f3bb8f8d7c7f00076dfb0fee0efd6763bddef47cefe7e3fd1f40016fdfc7ee87f7d9f8ffffff1f3bf9f8ffc7f0007ffff1ffe1ffbf9e3e7bb8c7ffeebe35fe3c001d87edbfbb83eee38f9efe71dedef78fef8b0007e3edfb77e1bbf9e3e7bf9c7fffffe3ffe3c001f8fffffff87ffff8fffeeb1fffbaf8d7fff00076dfb6feeeeffbae3fffffc77b7bde3fbf6c001fffb7eddfeef7bd8ef77bd1ffffff8ff6fd0005bf7fffbbbfdfffe3fffffc7fffffe3ffffc001fffffffffffe3fffbafd9fe35f07eb3bdb71ff80007b61f7778ef77bdd6778ffc1fecfdbf45fa0001ff86eff63ffffffd9fe3ff07fb3ffff1ff80007fe1ffff8fffd9ffbaf83fc6b7718fffb6e000e1bf83bbe3bdd6777bde0ff1fdfce2fdb7e80038ffa1bfd8fffd9fffff83fc7f7f38fffffe000e3ff87ffe3e7bf9eee3e3ff1afdd7f8fec38003b6feee0f8f9eee3bf9f8d7c7fbdef61ff1e0007edbfd85e3e7bf9efe7e3ff1ffffff8ffc78003fffffe1f8fffffffbaf8ffc6bf75ffffb6e000edbfbbbbe3fffbaffffe35f1fef7bdb7fff8001fb6ff7778ef77bddef78ffc7ffffdbf6dfa000fffeeeff63fffffffffe3ff1fffffffffff8003fffffffff1ffc6bf07fdd7d9facef6dc7fe3db00007dddfc6bf1ffc1fbded677b3efdb1ed8ffc00017fbbf1ffc7ff07ffffd9fecffffc7fe3ff00007ffffc7ff07fc6becffbaddc63ffedbf0dc001e0eeff1afc1ff1feb3b7bd7f38f6dfb7c7f000587eefc7ff07fc7fecffffdfce3ffffff1fc001e1ffff07fc7ff1adfceee3f75f1ff86fdb70007b83bfc1ff1afc7f771bf9ef7bc37e3fbf6c000fe177f07fc7ff1fdfcefe7ffff1ff8fffff0007f87ffc7ff1ffc6bffffbafdd7fffedbf6dc001eeeeff1ffc6bf1ffdd7fffbdef6dfffefdb0003fdddfc6bf1ffc7fbdedef7ffefdb7edfffc00177fbbf1ffc7ff1fffffffffffffffffffff0007fffffffffbafd9ff75f67eb3bdb71ff8f6c7b61f777fbafffff67ef7b59decfbf6c7b63ff17e85feef7bddef759dffff67fb3f6fd17e8bf47fe1bbfdffffffff67ffffd9fecffffc7fe3ff1ff87ffffffff67feebecffbaddc63ffedbf0df86fe0eeffbafd9ffffeb3b7bd7f38f6dfb7c7fa3ed87eef7bdd6777bdecffffdfce2fdb7ed1f78ffa1bfdffffd9fffffb3ffff7f38ffffffc7fe3ff87fffd9fffffeeb7f3bb8fdd7c7fe1bf6dfb0fee0eff67feebfffddc6fe7bdef0df8fefdb7c5bf85df59ddef77bd7f3bf9ffff47da3edbf7f1fba1fdf67fffffffdfcefe7ffff1ff8ffffffc7ff87fefe7bf9eee3ffffbafdd7f8fec3f61fb6feee0fbf9eee3bf9fdd7fffbdef61ff1ef8b7edbfd85eee3bf9efe7bdedef7ffef8b7c5fe3edfb77e1bbf9efe7bf9fffffffffffe3ff1ff8fffffff87ffffffffeebffffbafdd7fffedbf6dfb6feeeefffffeebffffdd7fffbdef6dfffefdb7edbfdddfeebfffffffbdedef7ffefdb7edfffedfb77fbbdef77bddef7fffffffffdbf6dfb6fdfffeeeff7ffffffffffffffffffffffffffffffffffffff
private def throughData : Nat := 0xfffc00000000000000000000000000000000000000fffc00000000000000000000000000000000000000fffc00000000000000000000000000000000002000fff800000000000000000000000000020000000001fff000000000000000000000200000000000000003ffe00000000000000000000000007000001c00e007ffc0000000000000000007000000e000000700000fff800000000000700000000007003800000000001fff0000000003800e0038000000000000000000003ffe00000000000009800002601300003801c00e0078000000009800001300002031c000000e007001e000098000000020310180000e007000000380078010184061018000000000007003801c0000001e00000000045000011408a0000490248124044440000045000008a000108424800040920490088804500000001084842000409204800048122011084221088420000000000902481240800044402
private def rejectData : Nat := 0xffffffffffffffffffff7fffffffecff67fe667ffffffffffffffffbffffffff67fffef5f9f55fffffffffffffdffffffffb3ffffffdfb67fb37fffffffffeffffffffffffffbd7debffff55f3ffffffeffffffffffffffdebfffbf6fffd7b7afffefffffffffffffffffbf6dfb7fffffecdfe7fffffffffd3fffff4ffa7fffffffffffffc4447fffffd3fffffa7ffffb5fffffffffffff1e889ffd3ffffffffb5fdaffffffffffffffffa27917fdaff6bfdaffffffffffffffffffffffe445e3ffffffffdf3ffff7cfbe7fffff1ff8ffc7fffc7ffffdf3ffffbe7fff7f5ff8fffffd3fe9fffe9fdf3fffffff7f5bfafffffd3fe9fffff97fff97bfaefebbfaffffffffffff2ff97fcbffffffe3ffffffffddbffff76fbb7fffeddf6efb77f777fffffddbffffbb7fff7bdf6efffefbb7dddfddffddbfffffff7bdbdefffefbb7ddfffdbf777f7fbdeef7bbdeffffffffffb7edbf6dfbfffdddff
private def coverData : Nat := 0xffffffffdd3ffff74fba7fffc91e48f247c4443ffffdd3ffffba7fff7b5e48fffce927491e888fdd3fffffff7b5bdafffce92749fff4b9227913bdaef6bbdafffffffffe9724b925cbffe445e2
private def allCols : Nat := 2^154 - 1

private def readRow (table i : Nat) : Nat := (table >>> (154 * i)) &&& allCols

private def matchCols (t : Bool) (cs : List (Nat × Nat)) (prev : Nat) (ps : List Nat) : Nat :=
  let n := cs.length
  let start := if n == 0 && t then readRow tripleData 0
    else if n ≤ (if t then 1 else 0) then allCols else readRow ordData prev
  let cut := cs.foldl (fun z (c,_) => z &&& readRow avoidData c) start
  ps.foldl (fun z p => z &&& readRow canonData p) cut

private def missingEdge (cs : List (Nat × Nat)) (j : Nat) : Bool :=
  cs.all fun (_,s) => s == 0 || s &&& edges[j]?.getD 0 != 0

private def completion (cs : List (Nat × Nat)) (bits covered candidates : Nat) : Nat :=
  let v := (List.range 4).foldl (fun z j =>
    if covered.testBit (j+8) then z else z &&& readRow coverData j) candidates
  (List.range 18).foldl (fun z j =>
    if bits.testBit j then z
    else z &&& readRow (if missingEdge cs j then rejectData else throughData) j) v

private def keyRoot (t : Bool) : List (List Nat) :=
  routes.filterMap fun (b,ds,_,_) => if t == b then some ds else none

private def keyStep (ks : List (List Nat)) (c : Nat) : List (List Nat) :=
  ks.filterMap fun cs =>
    match cs with
    | d :: ds => if c == d then some ds else none
    | [] => none

private def keyMask (ks : List (List Nat)) : Nat :=
  ks.foldl (fun z cs =>
    match cs with
    | [c] => z ||| (1 <<< c)
    | _ => z) 0

private def fastVisit (t : Bool) : Nat → List (Nat × Nat) → Nat → Nat → Nat → List Nat →
    List (List Nat) → Bool
  | 0, cs, bits, covered, prev, ps, ks =>
    let good := completion cs bits covered (matchCols t cs prev ps)
    good &&& keyMask ks == good
  | fuel+1, cs, bits, covered, prev, ps, ks =>
    let cand := matchCols t cs prev ps
    (List.range 154).all fun c =>
      if cand.testBit c then
        let (ds, bits', covered', prev', ps') := stateStep t cs bits covered prev ps c
        fastVisit t fuel ds bits' covered' prev' ps' (keyStep ks c)
      else true

private def fastFirst (t : Bool) (c : Nat) : Bool :=
  let (ds,bits,covered,prev,ps) := stateStep t [] 0 224 0 (List.range 144) c
  fastVisit t 2 ds bits covered prev ps (keyStep (keyRoot t) c)

private def encodeCols (f : Nat → Bool) : Nat :=
  (List.range 154).foldr (fun i z => if f i then z ||| (2^i) else z) 0

private theorem encode_bit {f : Nat → Bool} {c : Nat} (hc : c < 154) :
    (encodeCols f).testBit c = f c := by
  have h (xs : List Nat) :
      (xs.foldr (fun i z => if f i then z ||| (2^i) else z) 0).testBit c =
        (xs.contains c && f c) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldr_cons,List.contains_cons]
      by_cases ee : i = c
      · subst i
        cases hh : f c
        · rw [if_neg (by simp [hh]),ih]
          simp [hh]
        · rw [if_pos rfl,Nat.testBit_or,Nat.testBit_two_pow]
          simp [hh]
      · have eb : (c == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm ee)
        rw [eb,Bool.false_or]
        cases hh : f i
        · rw [if_neg (by simp [hh]),ih]
        · rw [if_pos rfl,Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false ee,Bool.or_false,ih]
  unfold encodeCols
  rw [h, List.contains_iff_mem.mpr (List.mem_range.mpr hc)]
  rfl

private def ordTest (p c : Nat) : Bool := decide (columnRank p ≤ columnRank c)
private def tripleTest (_ c : Nat) : Bool := supportAt c &&& 224 == 0
private def canonTest (p c : Nat) : Bool := decide (columnRank c ≤ columnRank (imageAt c p))
private def avoidTest (p c : Nat) : Bool := wordAt c &&& wordAt p == 0
private def throughTest (j c : Nat) : Bool := (wordAt c).testBit j
private def rejectTest (j c : Nat) : Bool :=
  (supportAt c == 0 || supportAt c &&& edges[j]?.getD 0 != 0) || throughTest j c
private def coverTest (j c : Nat) : Bool := (supportAt c).testBit (j+8)

private theorem tableChunk (s k : Nat) (table : Nat) (f : Nat → Nat → Bool)
    (h : (List.range' s k).all (fun j => readRow table j == encodeCols (f j)) = true)
    (i : Nat) (hl : s ≤ i) (hu : i < s+k) :
    readRow table i = encodeCols (f i) :=
  beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨hl,hu⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert0 :
    (List.range' 0 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert16 :
    (List.range' 16 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert32 :
    (List.range' 32 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert48 :
    (List.range' 48 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert64 :
    (List.range' 64 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert80 :
    (List.range' 80 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert96 :
    (List.range' 96 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert112 :
    (List.range' 112 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert128 :
    (List.range' 128 16).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ordCert144 :
    (List.range' 144 10).all (fun j => readRow ordData j == encodeCols (ordTest j)) = true :=
  by decide +kernel

private theorem ordBits {i c : Nat} (hi : i < 154) (hc : c < 154) :
    (readRow ordData i).testBit c = ordTest i c := by
  suffices he : readRow ordData i = encodeCols (ordTest i) by rw [he,encode_bit hc]
  by_cases h : i < 16
  · exact tableChunk _ _ _ _ ordCert0 i (by omega) h
  by_cases h : i < 32
  · exact tableChunk _ _ _ _ ordCert16 i (by omega) h
  by_cases h : i < 48
  · exact tableChunk _ _ _ _ ordCert32 i (by omega) h
  by_cases h : i < 64
  · exact tableChunk _ _ _ _ ordCert48 i (by omega) h
  by_cases h : i < 80
  · exact tableChunk _ _ _ _ ordCert64 i (by omega) h
  by_cases h : i < 96
  · exact tableChunk _ _ _ _ ordCert80 i (by omega) h
  by_cases h : i < 112
  · exact tableChunk _ _ _ _ ordCert96 i (by omega) h
  by_cases h : i < 128
  · exact tableChunk _ _ _ _ ordCert112 i (by omega) h
  by_cases h : i < 144
  · exact tableChunk _ _ _ _ ordCert128 i (by omega) h
  exact tableChunk _ _ _ _ ordCert144 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tripleCert0 :
    (List.range' 0 1).all (fun j => readRow tripleData j == encodeCols (tripleTest j)) = true :=
  by decide +kernel

private theorem tripleBits {i c : Nat} (hi : i < 1) (hc : c < 154) :
    (readRow tripleData i).testBit c = tripleTest i c := by
  suffices he : readRow tripleData i = encodeCols (tripleTest i) by rw [he,encode_bit hc]
  exact tableChunk _ _ _ _ tripleCert0 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert0 :
    (List.range' 0 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert16 :
    (List.range' 16 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert32 :
    (List.range' 32 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert48 :
    (List.range' 48 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert64 :
    (List.range' 64 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert80 :
    (List.range' 80 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert96 :
    (List.range' 96 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert112 :
    (List.range' 112 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem canonCert128 :
    (List.range' 128 16).all (fun j => readRow canonData j == encodeCols (canonTest j)) = true :=
  by decide +kernel

private theorem canonBits {i c : Nat} (hi : i < 144) (hc : c < 154) :
    (readRow canonData i).testBit c = canonTest i c := by
  suffices he : readRow canonData i = encodeCols (canonTest i) by rw [he,encode_bit hc]
  by_cases h : i < 16
  · exact tableChunk _ _ _ _ canonCert0 i (by omega) h
  by_cases h : i < 32
  · exact tableChunk _ _ _ _ canonCert16 i (by omega) h
  by_cases h : i < 48
  · exact tableChunk _ _ _ _ canonCert32 i (by omega) h
  by_cases h : i < 64
  · exact tableChunk _ _ _ _ canonCert48 i (by omega) h
  by_cases h : i < 80
  · exact tableChunk _ _ _ _ canonCert64 i (by omega) h
  by_cases h : i < 96
  · exact tableChunk _ _ _ _ canonCert80 i (by omega) h
  by_cases h : i < 112
  · exact tableChunk _ _ _ _ canonCert96 i (by omega) h
  by_cases h : i < 128
  · exact tableChunk _ _ _ _ canonCert112 i (by omega) h
  exact tableChunk _ _ _ _ canonCert128 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert0 :
    (List.range' 0 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert16 :
    (List.range' 16 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert32 :
    (List.range' 32 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert48 :
    (List.range' 48 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert64 :
    (List.range' 64 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert80 :
    (List.range' 80 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert96 :
    (List.range' 96 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert112 :
    (List.range' 112 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert128 :
    (List.range' 128 16).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem avoidCert144 :
    (List.range' 144 10).all (fun j => readRow avoidData j == encodeCols (avoidTest j)) = true :=
  by decide +kernel

private theorem avoidBits {i c : Nat} (hi : i < 154) (hc : c < 154) :
    (readRow avoidData i).testBit c = avoidTest i c := by
  suffices he : readRow avoidData i = encodeCols (avoidTest i) by rw [he,encode_bit hc]
  by_cases h : i < 16
  · exact tableChunk _ _ _ _ avoidCert0 i (by omega) h
  by_cases h : i < 32
  · exact tableChunk _ _ _ _ avoidCert16 i (by omega) h
  by_cases h : i < 48
  · exact tableChunk _ _ _ _ avoidCert32 i (by omega) h
  by_cases h : i < 64
  · exact tableChunk _ _ _ _ avoidCert48 i (by omega) h
  by_cases h : i < 80
  · exact tableChunk _ _ _ _ avoidCert64 i (by omega) h
  by_cases h : i < 96
  · exact tableChunk _ _ _ _ avoidCert80 i (by omega) h
  by_cases h : i < 112
  · exact tableChunk _ _ _ _ avoidCert96 i (by omega) h
  by_cases h : i < 128
  · exact tableChunk _ _ _ _ avoidCert112 i (by omega) h
  by_cases h : i < 144
  · exact tableChunk _ _ _ _ avoidCert128 i (by omega) h
  exact tableChunk _ _ _ _ avoidCert144 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem throughCert0 :
    (List.range' 0 16).all (fun j => readRow throughData j == encodeCols (throughTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem throughCert16 :
    (List.range' 16 2).all (fun j => readRow throughData j == encodeCols (throughTest j)) = true :=
  by decide +kernel

private theorem throughBits {i c : Nat} (hi : i < 18) (hc : c < 154) :
    (readRow throughData i).testBit c = throughTest i c := by
  suffices he : readRow throughData i = encodeCols (throughTest i) by rw [he,encode_bit hc]
  by_cases h : i < 16
  · exact tableChunk _ _ _ _ throughCert0 i (by omega) h
  exact tableChunk _ _ _ _ throughCert16 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rejectCert0 :
    (List.range' 0 16).all (fun j => readRow rejectData j == encodeCols (rejectTest j)) = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rejectCert16 :
    (List.range' 16 2).all (fun j => readRow rejectData j == encodeCols (rejectTest j)) = true :=
  by decide +kernel

private theorem rejectBits {i c : Nat} (hi : i < 18) (hc : c < 154) :
    (readRow rejectData i).testBit c = rejectTest i c := by
  suffices he : readRow rejectData i = encodeCols (rejectTest i) by rw [he,encode_bit hc]
  by_cases h : i < 16
  · exact tableChunk _ _ _ _ rejectCert0 i (by omega) h
  exact tableChunk _ _ _ _ rejectCert16 i (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverCert0 :
    (List.range' 0 4).all (fun j => readRow coverData j == encodeCols (coverTest j)) = true :=
  by decide +kernel

private theorem coverBits {i c : Nat} (hi : i < 4) (hc : c < 154) :
    (readRow coverData i).testBit c = coverTest i c := by
  suffices he : readRow coverData i = encodeCols (coverTest i) by rw [he,encode_bit hc]
  exact tableChunk _ _ _ _ coverCert0 i (by omega) (by omega)

private theorem foldAndBit {α : Type} (p : α → Nat) (xs : List α) (z c : Nat)
    (hz : z.testBit c = true) (hh : ∀ x ∈ xs, (p x).testBit c = true) :
    (xs.foldl (fun v x => v &&& p x) z).testBit c = true := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    apply ih
    · simp only [Nat.testBit_and,hz,Bool.true_and,hh x List.mem_cons_self]
    · exact fun x hx => hh x (List.mem_cons_of_mem _ hx)

private theorem foldTestBit {α : Type} (p : α → Bool) (q : α → Nat)
    (xs : List α) (z c : Nat) (hz : z.testBit c = true)
    (hh : ∀ x ∈ xs, p x = false → (q x).testBit c = true) :
    (xs.foldl (fun v x => if p x then v else v &&& q x) z).testBit c = true := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    apply ih
    · cases hx : p x
      · simp [hx,Nat.testBit_and,hz,hh x List.mem_cons_self hx]
      · simpa only [hx,if_true] using hz
    · exact fun x hx => hh x (List.mem_cons_of_mem _ hx)

private theorem match_sound {t : Bool} {cs : List (Nat × Nat)} {p bits c : Nat} {ps : List Nat}
    (hc : c < 154) (hp : p < 154) (hf : fitsChoice t cs.length c p bits ps = true)
    (hm : ∀ s ∈ cs, s.1 < 154 ∧ wordAt c &&& wordAt s.1 = 0)
    (hps : ∀ q ∈ ps, q < 144) :
    (matchCols t cs p ps).testBit c = true := by
  have hparts := Bool.and_eq_true_iff.mp hf
  have horder := (Bool.and_eq_true_iff.mp hparts.1).1
  unfold matchCols
  apply foldAndBit
  · apply foldAndBit
    · by_cases ht : (cs.length == 0) && t
      · rw [if_pos ht,tripleBits (by decide) hc]
        simpa only [tripleTest, if_pos ht] using horder
      · rw [if_neg ht]
        by_cases hn : cs.length ≤ (if t then 1 else 0)
        · rw [if_pos hn]
          exact (Nat.testBit_two_pow_sub_one 154 c).trans (decide_eq_true hc)
        · rw [if_neg hn,ordBits hp hc]
          rw [if_neg ht] at horder
          exact (Bool.or_eq_true_iff.mp horder).resolve_left (fun hh => hn (of_decide_eq_true hh))
    · intro s hs
      rw [avoidBits (hm s hs).1 hc]
      exact beq_iff_eq.mpr (hm s hs).2
  · intro q hq
    rw [canonBits (hps q hq) hc]
    exact List.all_eq_true.mp hparts.2 q hq

private theorem completion_sound {cs : List (Nat × Nat)} {bits covered candidates c : Nat}
    (hc : c < 154) (hm : candidates.testBit c = true)
    (hs : (covered ||| supportAt c) &&& 3840 = 3840)
    (ht : saturatedWords (cs ++ [(c,supportAt c)]) (bits ||| wordAt c) = true) :
    (completion cs bits covered candidates).testBit c = true := by
  unfold completion
  apply foldTestBit
  · apply foldTestBit _ _ _ _ _ hm
    intro j hj hcov
    have hlt := List.mem_range.mp hj
    rw [coverBits hlt hc]
    have hj' : ((3840 : Nat).testBit (j+8)) = true := by interval_cases j <;> decide
    have h := congrArg (fun m : Nat => m.testBit (j+8)) hs
    simpa only [Nat.testBit_and,Nat.testBit_or,hj',hcov,Bool.false_or,Bool.and_true,coverTest] using h
  · intro j hj hb
    have hlt := List.mem_range.mp hj
    have h := List.all_eq_true.mp ht j hj
    simp only [Nat.testBit_or,hb,Bool.false_or,List.all_append,List.all_cons,List.all_nil,
      Bool.and_true,Bool.or_eq_true,Bool.and_eq_true] at h
    by_cases hh : missingEdge cs j
    · rw [if_pos hh,rejectBits hlt hc]
      exact Bool.or_eq_true_iff.mpr (h.elim (fun hw => Or.inr hw) fun ha => Or.inl (Bool.or_eq_true_iff.mpr ha.2))
    · rw [if_neg hh,throughBits hlt hc]
      exact h.elim id (fun ha => False.elim (hh ha.1))

private theorem keyStep_mem {ks : List (List Nat)} {c : Nat} {xs : List Nat}
    (h : xs ∈ keyStep ks c) : c :: xs ∈ ks := by
  obtain ⟨ys,hy,he⟩ := List.mem_filterMap.mp h
  cases ys with
  | nil => simp [keyStep] at he
  | cons y ys =>
    by_cases hcy : c = y
    · subst y
      simp only [beq_self_eq_true,if_true,Option.some.injEq] at he
      rwa [← he]
    · simp [hcy] at he

private theorem keyRoot_mem {t : Bool} {xs : List Nat} (h : xs ∈ keyRoot t) :
    ∃ w k, (t,xs,w,k) ∈ routes := by
  obtain ⟨⟨b,bs,w,k⟩,hm,he⟩ := List.mem_filterMap.mp h
  by_cases hb : t = b
  · subst b
    simp only [beq_self_eq_true,if_true,Option.some.injEq] at he
    exact ⟨w,k,he ▸ hm⟩
  · simp [hb] at he

private theorem keyMask_mem {ks : List (List Nat)} {c : Nat}
    (h : (keyMask ks).testBit c = true) : [c] ∈ ks := by
  let add (z : Nat) (cs : List Nat) :=
    match cs with
    | [d] => z ||| (1 <<< d)
    | _ => z
  have hh (xs : List (List Nat)) (z : Nat) :
      (xs.foldl add z).testBit c = true → z.testBit c = true ∨ [c] ∈ xs := by
    induction xs generalizing z with
    | nil => exact Or.inl
    | cons x xs ih =>
      intro hx
      rcases ih (add z x) hx with h | h
      · cases x with
        | nil => exact Or.inl h
        | cons d ds =>
          cases ds with
          | nil =>
            change (z ||| (1 <<< d)).testBit c = true at h
            rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
            rcases Bool.or_eq_true_iff.mp h with hb | he
            · exact Or.inl hb
            · have heq : d = c := of_decide_eq_true he
              subst d
              exact Or.inr List.mem_cons_self
          | cons e es => exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact (hh ks 0 h).resolve_left (by simp)

private theorem fast_step {t : Bool} {f c bits covered prev : Nat} {cs : List (Nat × Nat)}
    {ps : List Nat} {ks : List (List Nat)}
    (h : fastVisit t (f+1) cs bits covered prev ps ks = true)
    (hc : c < 154) (hf : (matchCols t cs prev ps).testBit c = true) :
    let (ds,bits',covered',prev',ps') := stateStep t cs bits covered prev ps c
    fastVisit t f ds bits' covered' prev' ps' (keyStep ks c) = true := by
  have hh := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  simpa only [if_pos hf] using hh

private theorem fast_end {t : Bool} {c bits covered prev : Nat} {cs : List (Nat × Nat)}
    {ps : List Nat} {ks : List (List Nat)} (h : fastVisit t 0 cs bits covered prev ps ks = true)
    (hc : c < 154) (hm : (matchCols t cs prev ps).testBit c = true)
    (hs : (covered ||| supportAt c) &&& 3840 = 3840)
    (ht : saturatedWords (cs ++ [(c,supportAt c)]) (bits ||| wordAt c) = true) :
    [c] ∈ ks := by
  let good := completion cs bits covered (matchCols t cs prev ps)
  have he : good &&& keyMask ks = good := beq_iff_eq.mp h
  have hh := congrArg (fun z : Nat => z.testBit c) he
  have hg : good.testBit c = true := completion_sound hc hm hs ht
  simp only [Nat.testBit_and,hg,Bool.true_and] at hh
  exact keyMask_mem hh


private def labelAt (a : Labels) (m : Nat) : Fin 5 :=
  if h : m ∈ projected then a ⟨m,List.mem_toFinset.mpr h⟩ else 4

private theorem labelAt_line (a : Labels) (m : Line) : labelAt a m.val = a m := by
  simp [labelAt,List.mem_toFinset.mp m.property]

private def maskWord (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.bit (p x) (maskWord p xs)

private def vertexMask (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if p x then x else 0) ||| vertexMask p xs

private theorem vertexBit (p : Nat → Bool) (xs : List Nat) (j : Nat) :
    (vertexMask p xs).testBit j = true ↔ ∃ x ∈ xs, p x = true ∧ x.testBit j = true := by
  induction xs with
  | nil => simp [vertexMask]
  | cons x xs ih =>
    by_cases h : p x = true
    · simp only [vertexMask,h,if_true,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
      aesop
    · simp only [vertexMask,h,if_false,Nat.testBit_or,Nat.zero_testBit,Bool.false_eq_true,false_or,ih,List.mem_cons]
      aesop

private theorem maskWord_bit {p : Nat → Bool} {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    (maskWord p xs).testBit i = p xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [maskWord,Nat.testBit_bit_zero]
    | succ i => simpa [maskWord,Nat.testBit_bit_succ] using ih (by simpa using hi)

private theorem maskWord_bound (p : Nat → Bool) (xs : List Nat) :
    maskWord p xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [maskWord]
  | cons x xs ih =>
    cases hp : p x <;> simp [maskWord,Nat.bit,hp,pow_succ] <;> omega

private theorem maskWord_congr {p q : Nat → Bool} {xs ys : List Nat}
    (h : xs.length = ys.length)
    (he : ∀ i (hi : i < xs.length), p xs[i] = q (ys[i]'(h ▸ hi))) :
    maskWord p xs = maskWord q ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < xs.length
  · rw [maskWord_bit hi,maskWord_bit (h ▸ hi),he i hi]
  · have hb : 2 ^ xs.length ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((maskWord_bound p xs).trans_le hb),
      Nat.testBit_lt_two_pow ((maskWord_bound q ys).trans_le (h ▸ hb))]

private def matchingRows : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | x :: xs =>
    let cs := matchingRows xs
    (cs.map (fun (a,b) => (Nat.bit false a, b))) ++
    ((cs.filter (fun (_,b) => (x &&& b) == 0)).map (fun (a,b) => (Nat.bit true a,x ||| b)))

private theorem match_complete {xs : List Nat} {p : Nat → Bool}
    (h : xs.Pairwise fun x y => p x = true → p y = true → x &&& y = 0) :
    (maskWord p xs, vertexMask p xs) ∈ matchingRows xs := by
  induction xs with
  | nil => simp [maskWord,vertexMask,matchingRows]
  | cons m ms ih =>
    have ⟨hm,hs⟩ := List.pairwise_cons.mp h
    have hh := ih hs
    by_cases hpm : p m = true
    · have hz : m &&& vertexMask p ms = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and,Nat.zero_testBit]
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨hmj,hmsj⟩ := Bool.and_eq_true_iff.mp he
        obtain ⟨x,hx,hpx,hxj⟩ := (vertexBit p ms j).mp hmsj
        have hn := congrArg (fun b : Nat => b.testBit j) (hm x hx hpm hpx)
        simp [Nat.testBit_and,hmj,hxj] at hn
      simp only [matchingRows,maskWord,vertexMask,hpm,if_true,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hh,beq_iff_eq.mpr hz⟩,rfl⟩)
    · have hpm' := Bool.eq_false_iff.mpr hpm
      simp only [matchingRows,maskWord,vertexMask,hpm',Bool.false_eq_true,if_false,Nat.zero_or,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨_,hh,rfl⟩)

private theorem edges_data : edges.Nodup ∧ projected = 224 :: edges ∧ edges.length = 18 :=
  by decide +kernel

private theorem words_data :
    ((orbitBytes.map (fun (m,s,_) => (m,s))).toFinset) = (matchingRows edges).toFinset :=
  by decide +kernel

private def columnWord (a : Labels) (k : Fin 5) :=
  maskWord (fun m => labelAt a m == k) edges

private def columnSupport (a : Labels) (k : Fin 5) :=
  vertexMask (fun m => labelAt a m == k) edges

private theorem edge_is_line {m : Nat} (hm : m ∈ edges) : m ∈ projected := by
  rw [edges_data.2.1]
  exact List.mem_cons_of_mem _ hm

private theorem column_index {a : Labels} (ha : compatible a) (k : Fin 5) (hk : k ≠ 4) :
    ∃ c : Nat, c < orbitBytes.length ∧ wordAt c = columnWord a k ∧ supportAt c = columnSupport a k := by
  have hp : edges.Pairwise fun m n => (labelAt a m == k) = true →
      (labelAt a n == k) = true → m &&& n = 0 := by
    let E := edges.toFinset
    apply List.Pairwise.imp_of_mem (R := (· ≠ ·)) _ edges_data.1
    intro m n hm hn hne h1 h2
    let mm : Line := ⟨m,List.mem_toFinset.mpr (edge_is_line hm)⟩
    let nn : Line := ⟨n,List.mem_toFinset.mpr (edge_is_line hn)⟩
    change (labelAt a mm.val == k) = true at h1
    change (labelAt a nn.val == k) = true at h2
    rw [labelAt_line,beq_iff_eq] at h1 h2
    exact ha mm nn (fun h => hne (congrArg Subtype.val h)) (h1.trans h2.symm) (h1 ▸ hk)
  have hmem := List.mem_toFinset.mpr (match_complete hp)
  rw [← words_data] at hmem
  obtain ⟨row,hm,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,hi,?_,?_⟩
  · rw [(accessCols i hi).1]; exact congrArg Prod.fst heq
  · rw [(accessCols i hi).2]; exact congrArg Prod.snd heq


private structure Relabel where
  points : Equiv.Perm Point
  lines : Equiv.Perm Line
  frames : Equiv.Perm (Fin 5)
  tail : Equiv.Perm (Fin 4)
  none : frames 4 = 4
  triple : lines soleTriple = soleTriple
  outputMove : ∀ m k, move points (attachFrame m.val k) = attachFrame (lines m).val (frames k)
  ortho : ∀ m n, (lines m).val &&& (lines n).val = 0 ↔ m.val &&& n.val = 0
  outside : ∀ m i, (lines m).val.testBit (8 + (tail i).val) = m.val.testBit (8 + i.val)
  cross : (crossMasks.map (move points)).Perm crossMasks
  base : (baseMasks.map (move points)).Perm baseMasks

private def relabel (e : Relabel) (a : Labels) : Labels :=
  fun m => e.frames (a (e.lines.symm m))

private theorem relabel_apply (e : Relabel) (a : Labels) (m : Line) :
    relabel e a (e.lines m) = e.frames (a m) := by simp [relabel]

private theorem relabel_not_none (e : Relabel) (k : Fin 5) :
    e.frames k ≠ 4 ↔ k ≠ 4 := by rw [← e.none, e.frames.injective.ne_iff, e.none]

private theorem relabel_extends (e : Relabel) {a b : Labels} (h : extendsLabel a b) :
    extendsLabel (relabel e a) (relabel e b) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m n hne he hn
    obtain ⟨u,rfl⟩ := e.lines.surjective m
    obtain ⟨v,rfl⟩ := e.lines.surjective n
    rw [relabel_apply,relabel_apply] at he
    rw [relabel_apply,relabel_not_none] at hn
    exact (e.ortho u v).mpr (h.1 u v (fun h => hne (congrArg _ h)) (e.frames.injective he) hn)
  · intro m hm
    obtain ⟨u,rfl⟩ := e.lines.surjective m
    rw [relabel_apply,relabel_not_none] at hm
    rw [relabel_apply,relabel_apply,h.2.1 _ hm]
  · conv_lhs => rw [← e.triple, relabel_apply]
    conv_rhs => rw [← e.triple, relabel_apply]
    rw [h.2.2.1]
  · intro k hk
    obtain ⟨j,rfl⟩ := e.frames.surjective k
    rw [relabel_not_none] at hk
    have hu (f : Labels) : used (relabel e f) (e.frames j) ↔ used f j := by
      constructor
      · rintro ⟨m,hm⟩
        exact ⟨e.lines.symm m,e.frames.injective hm⟩
      · rintro ⟨m,hm⟩
        exact ⟨e.lines m,by rw [relabel_apply,hm]⟩
    rw [hu,hu,h.2.2.2 _ hk]

private theorem relabel_sat (e : Relabel) {a : Labels} (h : saturated a) :
    saturated (relabel e a) := by
  intro m hm ha k hk hu
  obtain ⟨m,rfl⟩ := e.lines.surjective m
  obtain ⟨k,rfl⟩ := e.frames.surjective k
  rw [relabel_apply,← e.none] at ha
  rw [relabel_not_none] at hk
  obtain ⟨n,hn⟩ := hu
  obtain ⟨n,rfl⟩ := e.lines.surjective n
  rw [relabel_apply] at hn
  obtain ⟨v,hv,hc⟩ := h m (fun hm' => hm (hm' ▸ e.triple))
    (e.frames.injective ha) k hk ⟨n,e.frames.injective hn⟩
  exact ⟨e.lines v,by rw [relabel_apply,hv],by rwa [ne_eq,e.ortho]⟩

private theorem relabel_support (e : Relabel) {a : Labels} (h : supports a) :
    supports (relabel e a) := by
  intro i hi
  obtain ⟨hlo,hhi⟩ := List.mem_range'_1.mp hi
  have hi' : i - 8 < 4 := by omega
  obtain ⟨j,hj⟩ := e.tail.surjective ⟨i-8,hi'⟩
  obtain ⟨m,hm,hbit⟩ := h (8+j.val)
    (List.mem_range'_1.mpr ⟨by omega,by have := j.isLt; omega⟩)
  refine ⟨e.lines m,by rwa [relabel_apply,relabel_not_none],?_⟩
  have eq : i = 8 + (e.tail j).val := by rw [hj]; simp; omega
  rwa [eq,e.outside]

private theorem relabel_output (e : Relabel) (a : Labels) :
    (output (relabel e a)).Perm ((output a).map (move e.points)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · unfold output
    apply List.Nodup.map_on
    · intro x _ y _ h
      exact Subtype.ext ((projection_attach _ _).symm.trans
        ((congrArg projection h).trans (projection_attach _ _)))
    · exact (by decide +kernel : projected.Nodup).attach
  · unfold output
    rw [List.map_map]
    apply List.Nodup.map_on
    · intro x _ y _ h
      let u : Line := ⟨x.val,List.mem_toFinset.mpr x.property⟩
      let v : Line := ⟨y.val,List.mem_toFinset.mpr y.property⟩
      change move e.points (attachFrame u.val (a u)) =
        move e.points (attachFrame v.val (a v)) at h
      rw [e.outputMove u (a u),e.outputMove v (a v)] at h
      have he := (projection_attach (e.lines u) _).symm.trans
        ((congrArg projection h).trans (projection_attach (e.lines v) _))
      have h' : u = v := e.lines.injective (Subtype.ext he)
      exact Subtype.ext (congrArg Subtype.val h')
    · exact (by decide +kernel : projected.Nodup).attach
  · ext m
    simp only [List.mem_toFinset,output_mem,List.mem_map]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := e.lines.surjective u
      exact ⟨_,⟨v,rfl⟩,by rw [e.outputMove,relabel_apply]⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨e.lines u,by rw [e.outputMove,relabel_apply]⟩

private theorem check_perm {xs ys : List Nat} {cs : List (List Nat)} (h : xs.Perm ys) :
    checkColors xs cs = checkColors ys cs := by
  unfold checkColors
  have hc : ([15,17,18,20,24] ++ xs).all cs.flatten.contains =
      ([15,17,18,20,24] ++ ys).all cs.flatten.contains :=
    (h.append_left _).all_eq
  have hf (p : Nat) : freePair xs p = freePair ys p := h.all_eq
  have hm : missing ⟨xs,cs⟩ = missing ⟨ys,cs⟩ := List.filter_congr fun p _ => by simp [missing,hf]
  rw [hc,hm]

private theorem output_lt (a : Labels) (m : Nat) (hm : m ∈ output a) : m < 4096 := by
  have h : projected.all (fun m => (List.finRange 5).all (fun k => attachFrame m k < 4096)) = true :=
    by decide +kernel
  obtain ⟨u,rfl⟩ := (output_mem a m).mp hm
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h u.val (List.mem_toFinset.mp u.property)) (a u) (List.mem_finRange _))

private theorem base_lt (m : Nat) (hm : m ∈ baseMasks) : m < 4096 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide : baseMasks.all (fun m => m < 4096) = true) m hm)

private theorem move_inverse_list {e : Equiv.Perm Point} {xs : List Nat} (h : ∀ x ∈ xs, x < 4096) :
    (xs.map (move e)).map (move e.symm) = xs := by
  rw [List.map_map]
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons,Function.comp_apply,move_symm (h m (by simp))]
    exact congrArg (List.cons m) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

private theorem relabel_pull (e : Relabel) {a : Labels} {cs : List (List Nat)}
    (hc : ∀ m ∈ cs.flatten, m < 4096) (h : checkColors (output (relabel e a)) cs = true) :
    ∃ ds, checkColors (output a) ds = true ∧ ∀ m ∈ ds.flatten, m < 4096 := by
  have hcross := (e.cross.map (move e.points.symm)).symm
  have hbase := (e.base.map (move e.points.symm)).symm
  rw [move_inverse_list cross_lt] at hcross
  rw [move_inverse_list base_lt] at hbase
  have h' := move_certificate hcross hbase hc h
  have hp := (relabel_output e a).map (move e.points.symm)
  rw [move_inverse_list (output_lt a)] at hp
  refine ⟨_,(check_perm hp).symm ▸ h',?_⟩
  simp only [flatten_map_inner]
  intro m hm
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hm
  exact encode12_lt _

private theorem moveMask_move {w : Nat} {e : Equiv.Perm Point}
    (he : ∀ i, (e i).val = pos w i.val) (m : Nat) : moveMask w m = move e m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [moveMask,moveMask_bits,List.mem_range,move,testBit_encode12_nat,
    mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i,hi,hb,h⟩
    exact ⟨e ⟨i,hi⟩,⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩,(he _).trans h⟩
  · rintro ⟨i,⟨k,hk,rfl⟩,h⟩
    exact ⟨k.val,k.isLt,(mem_filter.mp hk).2,(he k).symm.trans h⟩

private def movedLabel (w : Nat) (k : Fin 5) : Fin 5 :=
  if k = 4 then 4 else ⟨pos w k.val % 5, Nat.mod_lt _ (by decide)⟩

private def currentOutside (w : Nat) (j : Fin 4) : Fin 4 :=
  ⟨(pos w (8 + j.val) - 8) % 4, Nat.mod_lt _ (by decide)⟩

private def checkRelabel (w : Nat) : Bool :=
  checkPerm w &&
  (moveMask w 224 == 224) &&
  (projected.all (fun m => projected.contains (moveMask w m))) &&
  ((List.finRange 4).all (fun i => 8 ≤ pos w (8+i.val))) &&
  (projected.all (fun m => (List.finRange 5).all (fun k =>
    moveMask w (attachFrame m k) == attachFrame (moveMask w m) (movedLabel w k)))) &&
  decide ((baseMasks.map (moveMask w)).Perm baseMasks) &&
  decide ((crossMasks.map (moveMask w)).Perm crossMasks)

private theorem projected_lt (m : Line) : m.val < 4096 := by
  have h : projected.all (fun m => m < 4096) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h m.val (List.mem_toFinset.mp m.property))

private theorem of_checked_relabel {w : Nat} (hw : checkRelabel w = true) :
    ∃ e : Relabel,
      (∀ i, (e.points i).val = pos w i.val) ∧
      (∀ m, (e.lines m).val = moveMask w m.val) ∧ e.frames = movedLabel w := by
  simp only [checkRelabel,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem] at hw
  obtain ⟨⟨⟨⟨⟨⟨hperm,htr⟩,hl⟩,htail⟩,heq⟩,hb⟩,hc⟩ := hw
  obtain ⟨p,hp,hpw⟩ := perm_of_check hperm
  have hm (m : Nat) := moveMask_move hpw m
  let l (m : Line) : Line := ⟨moveMask w m.val,
    List.mem_toFinset.mpr (hl _ (List.mem_toFinset.mp m.property))⟩
  have li : Function.Injective l := fun m n e => Subtype.ext (move_inj (e := p)
    (projected_lt m) (projected_lt n) (by simpa only [l,hm] using congrArg Subtype.val e))
  have framePos (k : Fin 5) (hk : k ≠ 4) : pos w k.val < 4 := by
    have old : k.val < 4 := by
      have hneq := fun e => hk (Fin.ext e)
      have hlt := k.isLt
      omega
    have h := hp (Fin.castLE (by decide : 5 ≤ 12) k)
    rw [hpw] at h
    change stance (pos w k.val) = stance k.val at h
    by_contra! neg
    by_cases hv : pos w k.val = 4
    · simp [stance,old,hv] at h
    · simp [stance,old,not_lt.mpr neg,hv] at h
  have frame_val (k : Fin 5) (hk : k ≠ 4) :
      (movedLabel w k).val = pos w k.val := by
    simp [movedLabel,hk,Nat.mod_eq_of_lt ((framePos k hk).trans (by decide : 4 < 5))]
  have fi : Function.Injective (movedLabel w) := by
    intro a b he
    by_cases ha : a = 4
    · subst a
      by_contra hb
      have hb' : b ≠ 4 := Ne.symm hb
      have h := congrArg Fin.val he
      rw [frame_val b hb'] at h
      have hl := framePos b hb'
      change 4 = pos w b.val at h
      omega
    · by_cases hb : b = 4
      · subst b
        have h := congrArg Fin.val he
        rw [frame_val a ha] at h
        have hl := framePos a ha
        change pos w a.val = 4 at h
        omega
      · apply Fin.ext
        apply congrArg Fin.val (p.injective (_ : p (a.castLE (by decide : 5 ≤ 12)) =
          p (b.castLE (by decide : 5 ≤ 12))))
        apply Fin.ext
        rw [hpw,hpw]
        have h := congrArg Fin.val he
        rw [frame_val a ha,frame_val b hb] at h
        exact h
  have tailPos (j : Fin 4) :
      8 + (currentOutside w j).val = pos w (8 + j.val) := by
    have hj := j.isLt
    have h12 : 8 + j.val < 12 := by omega
    have h := (p ⟨8+j.val,h12⟩).isLt
    rw [hpw] at h
    change pos w (8 + j.val) < 12 at h
    have hlo := htail j (List.mem_finRange _)
    simp only [currentOutside, Nat.mod_eq_of_lt (by omega : pos w (8+j.val)-8 < 4)]
    omega
  have ti : Function.Injective (currentOutside w) := by
    intro a b hab
    have he := congrArg (fun k : Fin 4 => 8+k.val) hab
    rw [tailPos,tailPos] at he
    let aa : Point := ⟨8+a.val,by have := a.isLt; omega⟩
    let bb : Point := ⟨8+b.val,by have := b.isLt; omega⟩
    have h : aa = bb := p.injective (Fin.ext (by simpa [hpw,aa,bb] using he))
    have h' := congrArg Fin.val h
    change 8+a.val = 8+b.val at h'
    exact Fin.ext (by omega)
  let e : Relabel := {
    points := p
    lines := Equiv.ofBijective l ⟨li,Finite.injective_iff_surjective.mp li⟩
    frames := Equiv.ofBijective (movedLabel w) ⟨fi,Finite.injective_iff_surjective.mp fi⟩
    tail := Equiv.ofBijective (currentOutside w) ⟨ti,Finite.injective_iff_surjective.mp ti⟩
    none := rfl
    triple := Subtype.ext htr
    outputMove := fun m k => (hm _).symm.trans (heq m.val (List.mem_toFinset.mp m.property) k (List.mem_finRange _))
    ortho := fun m n => by
      change moveMask w m.val &&& moveMask w n.val = 0 ↔ _
      rw [hm,hm,← move_and,← move_zero p]
      exact ⟨move_inj (Nat.and_le_left.trans_lt (projected_lt m)) (by decide), congrArg _⟩
    outside := fun m i => by
      change (moveMask w m.val).testBit (8 + (currentOutside w i).val) = _
      rw [tailPos,hm]
      let j : Point := ⟨8+i.val,by have := i.isLt; omega⟩
      have eq : (p j).val = pos w (8+i.val) := hpw j
      rw [← eq,move_bit,dif_pos (p j).isLt,p.symm_apply_apply]
    cross := by rwa [show moveMask w = move p from funext hm] at hc
    base := by rwa [show moveMask w = move p from funext hm] at hb
  }
  exact ⟨e,hpw,fun _ => rfl,rfl⟩

private def relabelRefl : Relabel where
  points := Equiv.refl _
  lines := Equiv.refl _
  frames := Equiv.refl _
  tail := Equiv.refl _
  none := rfl
  triple := rfl
  outputMove := fun m k => by
    change move (Equiv.refl _) _ = _
    simpa [move] using encode12_decode12 (output_lt (fun _ => k) _ ((output_mem _ _).mpr ⟨m,rfl⟩))
  ortho := fun _ _ => Iff.rfl
  outside := fun _ _ => rfl
  cross := by
    apply List.Perm.of_eq
    conv_rhs => rw [← List.map_id crossMasks]
    apply List.map_congr_left
    intro m hm
    simpa [move] using encode12_decode12 (cross_lt m hm)
  base := by
    apply List.Perm.of_eq
    conv_rhs => rw [← List.map_id baseMasks]
    apply List.map_congr_left
    intro m hm
    simpa [move] using encode12_decode12 (base_lt m hm)

private def relabelTrans (e f : Relabel) : Relabel where
  points := e.points.trans f.points
  lines := e.lines.trans f.lines
  frames := e.frames.trans f.frames
  tail := e.tail.trans f.tail
  none := by simp [e.none,f.none]
  triple := by simp [e.triple,f.triple]
  outputMove := fun m k => by
    rw [← move_comp,e.outputMove,f.outputMove]
    rfl
  ortho := fun m n => (f.ortho (e.lines m) (e.lines n)).trans (e.ortho m n)
  outside := fun m i => (f.outside (e.lines m) (e.tail i)).trans (e.outside m i)
  cross := by
    have h := (e.cross.map (move f.points)).trans f.cross
    rw [List.map_map,show move f.points ∘ move e.points = move (e.points.trans f.points)
      from funext fun _ => move_comp _] at h
    exact h
  base := by
    have h := (e.base.map (move f.points)).trans f.base
    rw [List.map_map,show move f.points ∘ move e.points = move (e.points.trans f.points)
      from funext fun _ => move_comp _] at h
    exact h

private theorem relabel_trans (e f : Relabel) (a : Labels) :
    relabel (relabelTrans e f) a = relabel f (relabel e a) := rfl


private def col (a : Labels) (k : Fin 5) : Nat := matchingWords.idxOf (columnWord a k)

private theorem col_index {a : Labels} (ha : compatible a) (k : Fin 5) (hk : k ≠ 4) :
    col a k < orbitBytes.length ∧ wordAt (col a k) = columnWord a k ∧
      supportAt (col a k) = columnSupport a k := by
  obtain ⟨c,hc,hword,hs⟩ := column_index ha k hk
  have eq : col a k = c := by
    have data : (List.range orbitBytes.length).all (fun i => matchingWords.idxOf (wordAt i) == i) = true :=
      by decide +kernel
    have hi := beq_iff_eq.mp (List.all_eq_true.mp data c (List.mem_range.mpr hc))
    rwa [hword] at hi
  rw [eq]
  exact ⟨hc,hword,hs⟩

private def rankCol (a : Labels) (k : Fin 5) : Nat :=
  if col a k = 0 then 255 else col a k

private theorem rankCol_lt (a : Labels) (k : Fin 5) : rankCol a k < 256 := by
  have h := List.idxOf_le_length (a := columnWord a k) (l := matchingWords)
  have hl : matchingWords.length < 255 := by decide +kernel
  unfold rankCol col
  split <;> omega

private def rank (a : Labels) :=
  256^4 * (a soleTriple).val + 256^3 * rankCol a 0 + 256^2 * rankCol a 1 +
    256 * rankCol a 2 + rankCol a 3

private theorem rank_first {a b : Labels} (h : rank a ≤ rank b) :
    (a soleTriple).val ≤ (b soleTriple).val := by
  have h0 := rankCol_lt b 0
  have h1 := rankCol_lt b 1
  have h2 := rankCol_lt b 2
  have h3 := rankCol_lt b 3
  unfold rank at h
  omega

private theorem rank_column {a b : Labels} (h : rank a ≤ rank b) (hk : a soleTriple = b soleTriple)
    (i : Fin 4) (hi : ∀ j : Fin 4, j < i → rankCol a (j.castLE (by decide)) = rankCol b (j.castLE (by decide))) :
    rankCol a (i.castLE (by decide)) ≤ rankCol b (i.castLE (by decide)) := by
  have h0 := rankCol_lt b 0
  have h1 := rankCol_lt b 1
  have h2 := rankCol_lt b 2
  have h3 := rankCol_lt b 3
  unfold rank at h
  rw [hk] at h
  fin_cases i
  · change rankCol a 0 ≤ rankCol b 0
    omega
  · have e0 : rankCol a 0 = rankCol b 0 := hi 0 (by decide)
    rw [e0] at h
    change rankCol a 1 ≤ rankCol b 1
    omega
  · have e0 : rankCol a 0 = rankCol b 0 := hi 0 (by decide)
    have e1 : rankCol a 1 = rankCol b 1 := hi 1 (by decide)
    rw [e0,e1] at h
    change rankCol a 2 ≤ rankCol b 2
    omega
  · have e0 : rankCol a 0 = rankCol b 0 := hi 0 (by decide)
    have e1 : rankCol a 1 = rankCol b 1 := hi 1 (by decide)
    have e2 : rankCol a 2 = rankCol b 2 := hi 2 (by decide)
    rw [e0,e1,e2] at h
    change rankCol a 3 ≤ rankCol b 3
    omega

private theorem least_relabel (a : Labels) :
    ∃ e : Relabel, ∀ f : Relabel, rank (relabel e a) ≤ rank (relabel f (relabel e a)) := by
  classical
  let S : Finset Labels := Finset.univ.filter fun b => ∃ e : Relabel, b = relabel e a
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S rank
    ⟨relabel relabelRefl a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,relabelRefl,rfl⟩⟩
  obtain ⟨e,rfl⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨e,fun f => hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,relabelTrans e f,?_⟩)⟩
  exact (relabel_trans e f a).symm

private def swapWord (i j : Fin 4) : Nat :=
  (List.range 12).foldr (fun k a =>
    ((if k == i.val then j.val else if k == j.val then i.val else k) <<< (4*k)) ||| a) 0

private theorem swap_word (i j : Fin 4) :
    checkRelabel (swapWord i j) = true ∧
      (∀ k ∈ projected, moveMask (swapWord i j) k = k) ∧
      (∀ k, movedLabel (swapWord i j) k = Equiv.swap (i.castLE (by decide)) (j.castLE (by decide)) k) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem frameSwap (i j : Fin 4) :
    ∃ e : Relabel, e.lines = Equiv.refl _ ∧
      e.frames = Equiv.swap (i.castLE (by decide)) (j.castLE (by decide)) := by
  obtain ⟨e,_,hl,hf⟩ := of_checked_relabel (swap_word i j).1
  refine ⟨e,?_,?_⟩
  · ext m
    exact (hl m).trans ((swap_word i j).2.1 m.val (List.mem_toFinset.mp m.property))
  · ext k
    rw [hf,(swap_word i j).2.2 k]

private theorem col_swap {a : Labels} {e : Relabel} {i j : Fin 4} {k : Fin 5}
    (hl : e.lines = Equiv.refl _)
    (hf : e.frames = Equiv.swap (i.castLE (by decide)) (j.castLE (by decide))) :
    col (relabel e a) k = col a (e.frames k) := by
  unfold col columnWord
  congr 1
  apply maskWord_congr rfl
  intro n hn
  let m : Line := ⟨edges[n],List.mem_toFinset.mpr (edge_is_line (List.getElem_mem hn))⟩
  change (labelAt (relabel e a) m.val == k) = (labelAt a m.val == e.frames k)
  rw [labelAt_line,labelAt_line]
  simp [relabel,hl,hf,beq_iff_eq,Equiv.swap_apply_eq_iff]

private def minimalRank (a : Labels) : Prop :=
  ∀ f : Relabel, rank a ≤ rank (relabel f a)

private theorem minimal_triple {a : Labels} (h : minimalRank a) :
    a soleTriple = 4 ∨ a soleTriple = 0 := by
  by_cases hn : a soleTriple = 4
  · exact Or.inl hn
  right
  have hlt : (a soleTriple).val < 4 := by
    have hneq := fun e => hn (Fin.ext e)
    have hb := (a soleTriple).isLt
    omega
  let j : Fin 4 := ⟨(a soleTriple).val,hlt⟩
  obtain ⟨e,hl,hf⟩ := frameSwap 0 j
  have htr : relabel e a soleTriple = 0 := by
    simp only [relabel,hl,Equiv.refl_symm,Equiv.refl_apply,hf]
    have eq : j.castLE (by decide : 4 ≤ 5) = a soleTriple := rfl
    rw [← eq,Equiv.swap_apply_right]
    rfl
  have hh := rank_first (h e)
  rw [htr] at hh
  exact Fin.ext (by simpa using hh)

private theorem minimal_sorted {a : Labels} (h : minimalRank a) (i j : Fin 4)
    (hij : i < j) (ha : a soleTriple = 4 ∨ i ≠ 0) :
    rankCol a (i.castLE (by decide)) ≤ rankCol a (j.castLE (by decide)) := by
  obtain ⟨e,hl,hf⟩ := frameSwap i j
  have heq : a soleTriple = relabel e a soleTriple := by
    simp only [relabel,hl,Equiv.refl_symm,Equiv.refl_apply,hf]
    apply (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
    all_goals
      rcases minimal_triple h with hr | hr
      · rw [hr]
        intro eq
        have hf := congrArg Fin.val eq
        have h1 := i.isLt
        have h2 := j.isLt
        simp at hf
        omega
      · have hi0 := ha.resolve_left (by rw [hr]; decide)
        rw [hr]
        intro eq
        have hf := congrArg Fin.val eq
        change i.val < j.val at hij
        have hnon : 0 < i.val := Nat.pos_of_ne_zero (fun eq => hi0 (Fin.ext eq))
        simp at hf
        omega
  have hbefore (k : Fin 4) (hk : k < i) : rankCol a (k.castLE (by decide)) =
      rankCol (relabel e a) (k.castLE (by decide)) := by
    unfold rankCol
    have hm := col_swap (a := a) (k := k.castLE (by decide)) hl hf
    rw [hf,Equiv.swap_apply_of_ne_of_ne] at hm
    · rw [hm]
    all_goals intro eq; have hp := congrArg Fin.val eq; simp at hp; omega
  have hc := rank_column (h e) heq i hbefore
  have hm := col_swap (a := a) (k := i.castLE (by decide)) hl hf
  rw [hf,Equiv.swap_apply_left] at hm
  simpa only [rankCol,hm] using hc

private theorem outer_checked (p : Nat) (hp : p < 144) :
    checkRelabel (xyWords[p]?.getD 0) = true ∧
      ∀ k : Fin 5, movedLabel (xyWords[p]?.getD 0) k = k := by
  have h : (List.range 144).all (fun p =>
      checkRelabel (xyWords[p]?.getD 0) &&
      (List.finRange 5).all (fun k => movedLabel (xyWords[p]?.getD 0) k == k)) = true := by decide +kernel
  have q := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp))
  exact ⟨q.1,fun k => beq_iff_eq.mp (List.all_eq_true.mp q.2 k (List.mem_finRange _))⟩

private theorem edgeImage_spec (p j : Nat) (hp : p < 144) (hj : j < 18) :
    edgeImageIndex p j = edges.idxOf (moveMask (xyWords[p]?.getD 0) (edges[j]?.getD 0)) := by
  have h : (List.range 144).all (fun p => (List.range 18).all (fun j =>
     edgeImageIndex p j == edges.idxOf (moveMask (xyWords[p]?.getD 0) (edges[j]?.getD 0)))) = true :=
    by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp)) j
    (List.mem_range.mpr hj))

private def imageCheck (c p : Nat) : Bool :=
  let cp := imageAt c p
  let ws := wordAt c
  let wt := wordAt cp
  cp < orbitBytes.length &&
  (List.range 18).all (fun j => ws.testBit j == wt.testBit (edgeImageIndex p j))

private theorem col_move {a : Labels} (ha : compatible a) {p : Nat} (hp : p < 144)
    (hc : ∀ c < orbitBytes.length, imageCheck c p = true)
    (e : Relabel) (he : ∀ m, (e.lines m).val = moveMask (xyWords[p]?.getD 0) m.val)
    (hf : ∀ k, e.frames k = k) (k : Fin 5) (hk : k ≠ 4) :
    col (relabel e a) k = imageAt (col a k) p := by
  have hs : compatible (relabel e a) :=
    (relabel_extends e (a := a) (b := a) ⟨ha, by simp, rfl, fun _ _ => Iff.rfl⟩).1
  obtain ⟨hn,hw,_⟩ := col_index ha k hk
  obtain ⟨hr,hw',_⟩ := col_index hs k hk
  have hdata := hc _ hn
  simp only [imageCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hdata
  let c := imageAt (col a k) p
  have hce : c < orbitBytes.length := hdata.1
  have imgWord : wordAt c = columnWord (relabel e a) k := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 18
    · have hjl : j < edges.length := by rwa [edges_data.2.2]
      let m : Line := ⟨edges[j],List.mem_toFinset.mpr (edge_is_line (List.getElem_mem hjl))⟩
      obtain ⟨n,hnl⟩ := e.lines.surjective m
      have hns : n.val ∈ edges := by
        have h : n.val ∈ 224 :: edges :=
          (congrArg (fun l : List Nat => n.val ∈ l) edges_data.2.1) ▸ List.mem_toFinset.mp n.property
        rw [List.mem_cons] at h
        rcases h with h | h
        · have hntr : n = soleTriple := Subtype.ext h
          rw [hntr,e.triple] at hnl
          have bad : 224 ∈ edges := by
            have heq : edges[j] = 224 := congrArg Subtype.val hnl.symm
            exact (congrArg (· ∈ edges) heq).mp (List.getElem_mem hjl)
          exact False.elim ((by decide +kernel : 224 ∉ edges) bad)
        · exact h
      obtain ⟨l,hl,helem⟩ := List.mem_iff_getElem.mp hns
      have hle : l < 18 := by rwa [edges_data.2.2] at hl
      have hlookup := hdata.2 l (List.mem_range.mpr hle)
      have hmap : moveMask (xyWords[p]?.getD 0) edges[l] = edges[j] :=
        (congrArg (moveMask (xyWords[p]?.getD 0)) helem).trans
          ((he n).symm.trans (congrArg Subtype.val hnl))
      have hidx : edges.idxOf edges[j] = j := edges_data.1.idxOf_getElem j hjl
      have hget : edges[l]?.getD 0 = edges[l] := by
        rw [List.getElem?_eq_getElem hl]
        rfl
      have himg : edgeImageIndex p l = j :=
        (edgeImage_spec p l hp hle).trans
          ((congrArg (fun q => edges.idxOf (moveMask (xyWords[p]?.getD 0) q)) hget).trans
          ((congrArg (fun q => edges.idxOf q) hmap).trans hidx))
      rw [himg,hw] at hlookup
      rw [← hlookup,columnWord,maskWord_bit hl]
      rw [columnWord,maskWord_bit hjl]
      rw [helem]
      change (labelAt a n.val == k) = (labelAt (relabel e a) m.val == k)
      rw [labelAt_line,labelAt_line,← hnl,relabel_apply,hf]
    · have hbound : 2 ^ 18 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hmax : wordAt c < 2 ^ 18 := by
        have q : (List.range orbitBytes.length).all (fun c => wordAt c < 2^18) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp q _ (List.mem_range.mpr hce))
      have ho := maskWord_bound (fun m => labelAt (relabel e a) m == k) edges
      rw [edges_data.2.2] at ho
      exact (Nat.testBit_lt_two_pow (hmax.trans_le hbound)).trans
        ((Nat.testBit_lt_two_pow (ho.trans_le hbound)).symm)
  have data : (List.range orbitBytes.length).all (fun i => matchingWords.idxOf (wordAt i) == i) = true :=
    by decide +kernel
  have hidx := beq_iff_eq.mp (List.all_eq_true.mp data c (List.mem_range.mpr hce))
  rw [imgWord] at hidx
  exact hidx


private def frameLabel (i : Fin 4) : Fin 5 := i.castLE (by decide)
private def plan (a : Labels) (i : Fin 4) : Nat := col a (frameLabel i)
private def attaching (a : Labels) : Bool := decide (a soleTriple ≠ 4)

private theorem frameLabel_ne (i : Fin 4) : frameLabel i ≠ 4 := by
  intro h
  have h' := congrArg Fin.val h
  exact (Nat.ne_of_lt i.isLt) h'

private theorem plan_bound {a : Labels} (ha : compatible a) (i : Fin 4) :
    plan a i < orbitBytes.length := (col_index ha _ (frameLabel_ne i)).1

private theorem plan_word {a : Labels} (ha : compatible a) (i : Fin 4) :
    wordAt (plan a i) = columnWord a (frameLabel i) :=
  (col_index ha _ (frameLabel_ne i)).2.1

private theorem plan_support {a : Labels} (ha : compatible a) (i : Fin 4) :
    supportAt (plan a i) = columnSupport a (frameLabel i) :=
  (col_index ha _ (frameLabel_ne i)).2.2

private theorem plan_word_bit {a : Labels} (ha : compatible a) (i : Fin 4) (j : Nat)
    (hj : j < edges.length) :
    (wordAt (plan a i)).testBit j = (labelAt a edges[j] == frameLabel i) := by
  rw [plan_word ha,columnWord,maskWord_bit hj]

private theorem plan_disjoint {a : Labels} (ha : compatible a) {i j : Fin 4} (hij : i ≠ j) :
    wordAt (plan a i) &&& wordAt (plan a j) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp he
  by_cases h : k < edges.length
  · rw [plan_word_bit ha _ _ h,beq_iff_eq] at hx hy
    exact hij (Fin.ext (congrArg (fun k : Fin 5 => k.val) (hx.symm.trans hy)))
  · have hk := maskWord_bound (fun m => labelAt a m == frameLabel i) edges
    rw [← columnWord,← plan_word ha] at hk
    rw [Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hx
    contradiction

private theorem plan_triple {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (h : attaching a = true) :
    supportAt (plan a 0) &&& 224 = 0 := by
  have ht : a soleTriple = 0 := (minimal_triple hmin).resolve_left (of_decide_eq_true h)
  rw [plan_support ha,columnSupport]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨x,hx,hf,hbit⟩ := (vertexBit _ _ _).mp hs
  let m : Line := ⟨x,List.mem_toFinset.mpr (edge_is_line hx)⟩
  have he : a m = 0 := by
    change (labelAt a m.val == frameLabel 0) = true at hf
    rwa [labelAt_line,beq_iff_eq] at hf
  have hne : m ≠ soleTriple := by
    intro h
    have ht : x = 224 := congrArg Subtype.val h
    exact (by decide +kernel : 224 ∉ edges) (ht ▸ hx)
  have ho := ha m soleTriple hne (he.trans ht.symm) (he ▸ by decide)
  have bad := congrArg (fun n : Nat => n.testBit j) ho
  change (x &&& 224).testBit j = (0 : Nat).testBit j at bad
  simp [Nat.testBit_and,hbit,hb] at bad

private theorem plan_order {a : Labels} (hmin : minimalRank a)
    {i j : Fin 4} (hij : i < j) (h : attaching a = false ∨ i ≠ 0) :
    columnRank (plan a i) ≤ columnRank (plan a j) := by
  apply minimal_sorted hmin i j hij
  exact h.imp (fun h => Classical.not_not.mp (of_decide_eq_false h)) id

private theorem plan_orbit {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (him : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true)
    (i : Fin 4) (p : Nat) (hp : p < 144)
    (hprev : ∀ j : Fin 4, j < i → imageAt (plan a j) p = plan a j) :
    columnRank (plan a i) ≤ columnRank (imageAt (plan a i) p) := by
  obtain ⟨hv,hf⟩ := outer_checked p hp
  obtain ⟨e,_,he,hframe⟩ := of_checked_relabel hv
  have hfi (k : Fin 5) : e.frames k = k := by rw [hframe,hf]
  have hm (j : Fin 4) : plan (relabel e a) j = imageAt (plan a j) p :=
    col_move ha hp (him p hp) e he hfi (frameLabel j) (frameLabel_ne j)
  have htr : a soleTriple = relabel e a soleTriple := by
    rw [← e.triple,relabel_apply,hfi,e.triple]
  have hbefore (j : Fin 4) (hji : j < i) :
      rankCol a (frameLabel j) = rankCol (relabel e a) (frameLabel j) := by
    change columnRank (plan a j) = columnRank (plan (relabel e a) j)
    rw [hm,hprev j hji]
  have main := rank_column (hmin e) htr i hbefore
  change columnRank (plan a i) ≤ columnRank (plan (relabel e a) i) at main
  rwa [hm] at main

private def planList (a : Labels) : List Nat := [plan a 0,plan a 1,plan a 2,plan a 3]

private def coveredPlan (a : Labels) : List (Nat × Nat) :=
  (List.finRange 4).map (fun i => (plan a i,valueAt (attaching a) i.val (plan a i)))

private def bitsPlan (a : Labels) : Nat :=
  (planList a).foldl (fun b c => b ||| wordAt c) 0

private def supportPlan (a : Labels) : Nat :=
  (coveredPlan a).foldl (fun b s => b ||| s.2) 224

private theorem foldOrBit {α : Type} (f : α → Nat) (xs : List α) (v j : Nat)
    (h : ∃ x ∈ xs, (f x).testBit j = true) :
    (xs.foldl (fun u x => u ||| f x) v).testBit j = true := by
  have h₀ (xs : List α) (v : Nat) :
      v.testBit j = true ∨ (∃ x ∈ xs, (f x).testBit j = true) →
      (xs.foldl (fun u x => u ||| f x) v).testBit j = true := by
    induction xs generalizing v with
    | nil => simp
    | cons x xs ih =>
      intro hv
      apply ih
      rcases hv with hv | ⟨y,hy,hh⟩
      · exact Or.inl (by simp [Nat.testBit_or,hv])
      · rcases List.mem_cons.mp hy with rfl | hm
        · exact Or.inl (by simp [Nat.testBit_or,hh])
        · exact Or.inr ⟨y,hm,hh⟩
  exact h₀ xs v (Or.inr h)

private theorem label_lt {k : Fin 5} (h : k ≠ 4) : k.val < 4 := by
  have hn : k.val ≠ 4 := fun he => h (Fin.ext he)
  have hb := k.isLt
  omega

set_option maxRecDepth 2048 in
private theorem plan_covers {a : Labels} (ha : compatible a) (hs : supports a) :
    supportPlan a &&& 3840 = 3840 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases hb : (3840 : Nat).testBit j with
  | false => simp
  | true =>
    have hmem : j ∈ List.range' 8 4 := by
      have hlt : j < 12 := by
        by_contra! h
        rw [Nat.testBit_lt_two_pow ((by decide : 3840 < 2^12).trans_le
          (Nat.pow_le_pow_right (by decide) h))] at hb
        contradiction
      revert hb
      interval_cases j <;> decide
    obtain ⟨m,hm,hbit⟩ := hs j hmem
    let i : Fin 4 := ⟨(a m).val,label_lt hm⟩
    have hi : frameLabel i = a m := rfl
    have hh : m.val ∈ edges := by
      have hmp : m.val ∈ 224 :: edges :=
        (congrArg (fun l : List Nat => m.val ∈ l) edges_data.2.1) ▸ List.mem_toFinset.mp m.property
      rw [List.mem_cons] at hmp
      rcases hmp with he | he
      · rw [he] at hbit
        have hj := List.mem_range'_1.mp hmem
        have hpow : (2 : Nat)^8 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj.1
        have hf : (224 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow ((by decide : 224 < 2^8).trans_le hpow)
        exact False.elim (Bool.noConfusion (hf.symm.trans hbit))
      · exact he
    have hm' : (supportAt (plan a i)).testBit j = true := by
      rw [plan_support ha,columnSupport,vertexBit]
      exact ⟨m.val,hh,by simp [labelAt_line,hi],hbit⟩
    have hv : (valueAt (attaching a) i.val (plan a i)).testBit j = true := by
      simp [valueAt,Nat.testBit_or,hm']
    have hmemb : (plan a i,valueAt (attaching a) i.val (plan a i)) ∈ coveredPlan a :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have hbit' : (supportPlan a).testBit j = true :=
      foldOrBit Prod.snd (coveredPlan a) 224 j ⟨_,hmemb,hv⟩
    simp only [hbit',Bool.true_and]

set_option maxRecDepth 2048 in
private theorem plan_saturated {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (hs : saturated a) : saturatedWords (coveredPlan a) (bitsPlan a) = true := by
  unfold saturatedWords
  apply List.all_eq_true.mpr
  intro j hj
  have hjl : j < edges.length := by rw [edges_data.2.2]; exact List.mem_range.mp hj
  let m : Line := ⟨edges[j],List.mem_toFinset.mpr (edge_is_line (List.getElem_mem hjl))⟩
  have hnot : m ≠ soleTriple := by
    intro h
    have ht : edges[j] = 224 := congrArg Subtype.val h
    exact (by decide +kernel : 224 ∉ edges) (ht ▸ List.getElem_mem hjl)
  by_cases h : (bitsPlan a).testBit j = true
  · simp [saturatedWords,h]
  · have hm : a m = 4 := by
      by_contra hn
      let i : Fin 4 := ⟨(a m).val,label_lt hn⟩
      have hi : frameLabel i = a m := rfl
      have hb : (wordAt (plan a i)).testBit j = true := by
        rw [plan_word_bit ha _ _ hjl]
        change (labelAt a m.val == frameLabel i) = true
        simp [labelAt_line,hi]
      have hmem (k : Fin 4) : plan a k ∈ planList a := by
        fin_cases k <;> simp [planList]
      exact h (foldOrBit wordAt (planList a) 0 j ⟨_,hmem i,hb⟩)
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro s hmem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
    let k := frameLabel i
    let v := valueAt (attaching a) i.val (plan a i)
    by_cases hz : v = 0
    · simp [v,hz]
    have hused : used a k := by
      by_cases ht : attaching a && i.val == 0
      · have hi := Bool.and_eq_true_iff.mp ht
        have hv : i = 0 := Fin.ext (beq_iff_eq.mp hi.2)
        have ha0 := (minimal_triple hmin).resolve_left (of_decide_eq_true hi.1)
        exact ⟨soleTriple,by rw [ha0]; exact congrArg frameLabel hv.symm⟩
      · have hn : columnSupport a k ≠ 0 := by
          intro eq
          apply hz
          simp [v,valueAt,ht,plan_support ha,k,eq]
        have hbit : ∃ j, (columnSupport a k).testBit j = true := by
          by_contra! hb
          apply hn
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.zero_testBit]
          exact Bool.eq_false_iff.mpr (hb j)
        obtain ⟨j,hj⟩ := hbit
        obtain ⟨n,hn,ha',_⟩ := (vertexBit _ _ _).mp hj
        let nn : Line := ⟨n,List.mem_toFinset.mpr (edge_is_line hn)⟩
        change (labelAt a nn.val == k) = true at ha'
        rw [labelAt_line,beq_iff_eq] at ha'
        exact ⟨nn,ha'⟩
    obtain ⟨n,hn,hmeet⟩ := hs m hnot hm k (frameLabel_ne i) hused
    have hsub : n.val &&& v = n.val := by
      by_cases he : n = soleTriple
      · subst n
        have htr : attaching a = true := decide_eq_true (show a soleTriple ≠ 4 by intro eq; exact frameLabel_ne i (hn.symm.trans eq))
        have hn0 : a soleTriple = 0 := (minimal_triple hmin).resolve_left (of_decide_eq_true htr)
        have hi0 : i.val = 0 := (congrArg Fin.val (hn.symm.trans hn0))
        apply Nat.eq_of_testBit_eq
        intro l
        simp only [soleTriple,v,valueAt,htr,hi0,beq_self_eq_true,Bool.and_self,if_true,
          Nat.testBit_and,Nat.testBit_or]
        cases (224 : Nat).testBit l <;> simp
      · have hnedge : n.val ∈ edges := by
          have h : n.val ∈ 224 :: edges :=
            (congrArg (fun l : List Nat => n.val ∈ l) edges_data.2.1) ▸ List.mem_toFinset.mp n.property
          rw [List.mem_cons] at h
          exact h.resolve_left (fun h' => he (Subtype.ext h'))
        apply Nat.eq_of_testBit_eq
        intro l
        rw [Nat.testBit_and]
        cases hbit : n.val.testBit l <;> simp only [Bool.false_and,Bool.true_and]
        have hs' : (columnSupport a k).testBit l = true :=
          (vertexBit _ _ _).mpr ⟨n.val,hnedge,by simp [labelAt_line,hn],hbit⟩
        simp [v,valueAt,plan_support ha,k,Nat.testBit_or,hs']
    apply Bool.or_eq_true_iff.mpr
    right
    rw [List.getElem?_eq_getElem hjl,Option.getD_some,bne_iff_ne]
    intro eq
    apply hmeet
    change edges[j] &&& n.val = 0
    calc
      edges[j] &&& n.val = edges[j] &&& (n.val &&& v) := congrArg _ hsub.symm
      _ = (v &&& edges[j]) &&& n.val := by ac_rfl
      _ = 0 := by rw [eq,Nat.zero_and]

private def planPrefix (a : Labels) : Nat → List (Nat × Nat) × Nat × Nat × Nat × List Nat
  | 0 => ([],0,224,0,List.range 144)
  | n+1 =>
    if h : n < 4 then
      let (cs,bits,sup,prev,ps) := planPrefix a n
      stateStep (attaching a) cs bits sup prev ps (plan a ⟨n,h⟩)
    else planPrefix a n

private theorem partial_size (a : Labels) (i : Fin 4) :
    (planPrefix a i.val).1.length = i.val := by fin_cases i <;> rfl

private theorem partial_perm (a : Labels) (i : Fin 4) (p : Nat)
    (hp : p ∈ (planPrefix a i.val).2.2.2.2) :
    p < 144 ∧ ∀ j : Fin 4, j < i → imageAt (plan a j) p = plan a j := by
  have run (n : Nat) (hn : n ≤ 4) (h : p ∈ (planPrefix a n).2.2.2.2) :
      p < 144 ∧ ∀ j : Fin 4, j.val < n → imageAt (plan a j) p = plan a j := by
    induction n with
    | zero => exact ⟨List.mem_range.mp h,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ n ih =>
      have hb : n < 4 := by omega
      rw [planPrefix,dif_pos hb] at h
      change p ∈ ((planPrefix a n).2.2.2.2.filter (fun q =>
        imageAt (plan a ⟨n,hb⟩) q == plan a ⟨n,hb⟩)) at h
      obtain ⟨ha,he⟩ := List.mem_filter.mp h
      obtain ⟨hr,hj⟩ := ih (by omega) ha
      refine ⟨hr,fun j hlt => ?_⟩
      by_cases eq : j.val = n
      · have e : j = (⟨n,hb⟩ : Fin 4) := Fin.ext eq
        exact e.symm ▸ beq_iff_eq.mp he
      · exact hj j (by omega)
  exact run i.val (by omega) hp

set_option maxRecDepth 2048 in
private theorem partial_disjoint {a : Labels} (ha : compatible a) (i : Fin 4) :
    wordAt (plan a i) &&& (planPrefix a i.val).2.1 = 0 := by
  fin_cases i
  · exact Nat.and_zero _
  · change wordAt (plan a 1) &&& (0 ||| wordAt (plan a 0)) = 0
    rw [Nat.zero_or]
    exact plan_disjoint ha (i := 1) (j := 0) (by decide)
  · change wordAt (plan a 2) &&& (0 ||| wordAt (plan a 0) ||| wordAt (plan a 1)) = 0
    simp only [Nat.zero_or,Nat.and_or_distrib_left, plan_disjoint ha (i := 2) (j := 0) (by decide),
      plan_disjoint ha (i := 2) (j := 1) (by decide)]
  · change wordAt (plan a 3) &&& (0 ||| wordAt (plan a 0) ||| wordAt (plan a 1) ||| wordAt (plan a 2)) = 0
    simp only [Nat.zero_or,Nat.and_or_distrib_left,plan_disjoint ha (i := 3) (j := 0) (by decide),
      plan_disjoint ha (i := 3) (j := 1) (by decide),plan_disjoint ha (i := 3) (j := 2) (by decide)]

private theorem partial_fits {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (him : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true)
    (i : Fin 4) :
    fitsChoice (attaching a) (planPrefix a i.val).1.length (plan a i)
      (planPrefix a i.val).2.2.2.1 (planPrefix a i.val).2.1 (planPrefix a i.val).2.2.2.2 = true := by
  unfold fitsChoice
  rw [partial_size]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,beq_iff_eq.mpr (partial_disjoint ha i)⟩,?_⟩
  · cases ht : attaching a
    · fin_cases i
      · rfl
      · exact decide_eq_true (plan_order hmin (i := 0) (j := 1) (by decide) (Or.inl ht))
      · exact decide_eq_true (plan_order hmin (i := 1) (j := 2) (by decide) (Or.inl ht))
      · exact decide_eq_true (plan_order hmin (i := 2) (j := 3) (by decide) (Or.inl ht))
    · fin_cases i
      · exact beq_iff_eq.mpr (plan_triple ha hmin ht)
      · rfl
      · exact decide_eq_true (plan_order hmin (i := 1) (j := 2) (by decide) (Or.inr (by decide)))
      · exact decide_eq_true (plan_order hmin (i := 2) (j := 3) (by decide) (Or.inr (by decide)))
  · apply List.all_eq_true.mpr
    intro p hp
    have h := partial_perm a i p hp
    exact decide_eq_true (plan_orbit ha hmin him i p h.1 h.2)

private theorem cols_size : orbitBytes.length = 154 := by decide +kernel

private theorem planPrior {a : Labels} (i : Fin 4) {s : Nat × Nat}
    (h : s ∈ (planPrefix a i.val).1) :
    ∃ j : Fin 4, j < i ∧ s.1 = plan a j := by
  have he : (planPrefix a i.val).1 = (coveredPlan a).take i.val := by
    fin_cases i <;> rfl
  rw [he] at h
  obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp h
  have hj₁ := (Nat.lt_min.mp hj).1
  let k : Fin 4 := ⟨j,hj₁.trans i.isLt⟩
  refine ⟨k,hj₁,?_⟩
  rw [← he]
  simp [coveredPlan,k]

private theorem planMatches {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (him : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true) (i : Fin 4) :
    (matchCols (attaching a) (planPrefix a i.val).1 (planPrefix a i.val).2.2.2.1
      (planPrefix a i.val).2.2.2.2).testBit (plan a i) = true := by
  apply match_sound (bits := (planPrefix a i.val).2.1)
  · rw [← cols_size]; exact plan_bound ha i
  · have hb (j : Fin 4) : plan a j < 154 := cols_size ▸ plan_bound ha j
    fin_cases i
    · exact (by decide : 0 < 154)
    · exact hb 0
    · exact hb 1
    · exact hb 2
  · exact partial_fits ha hmin him i
  · intro s h
    obtain ⟨j,hj,hs⟩ := planPrior i h
    rw [hs,← cols_size]
    exact ⟨plan_bound ha j, plan_disjoint ha ((ne_of_lt hj).symm)⟩
  · exact fun p hp => (partial_perm a i p hp).1

set_option maxRecDepth 2048 in
private theorem plan_lookup {a : Labels} (ha : compatible a) (hmin : minimalRank a)
    (hs : supports a) (hsat : saturated a)
    (him : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true)
    (hfirst : ∀ t, (firstCols t).all (fastFirst t) = true) :
    lookup (attaching a) (planList a) = true := by
  have hf := partial_fits ha hmin him
  have hm := planMatches ha hmin him
  have hb (i : Fin 4) : plan a i < 154 := cols_size ▸ plan_bound ha i
  have hmem : plan a 0 ∈ firstCols (attaching a) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (plan_bound ha 0),hf 0⟩
  have h := List.all_eq_true.mp (hfirst (attaching a)) _ hmem
  let ks := keyStep (keyRoot (attaching a)) (plan a 0)
  have h2 : fastVisit (attaching a) 2 (planPrefix a 1).1 (planPrefix a 1).2.1
      (planPrefix a 1).2.2.1 (planPrefix a 1).2.2.2.1 (planPrefix a 1).2.2.2.2 ks = true := h
  have h1 := fast_step h2 (hb 1) (hm 1)
  have h0 := fast_step h1 (hb 2) (hm 2)
  have hc : (planPrefix a 3).2.2.1 ||| supportAt (plan a 3) = supportPlan a := by
    have h : valueAt (attaching a) 3 (plan a 3) = supportAt (plan a 3) := by simp [valueAt]
    rw [← h]
    rfl
  have hb' : (planPrefix a 3).2.1 ||| wordAt (plan a 3) = bitsPlan a := rfl
  have hl : (planPrefix a 3).1 ++ [(plan a 3,supportAt (plan a 3))] = coveredPlan a := by
    have h : valueAt (attaching a) 3 (plan a 3) = supportAt (plan a 3) := by simp [valueAt]
    rw [← h]
    rfl
  have hh : [plan a 3] ∈ keyStep (keyStep ks (plan a 1)) (plan a 2) :=
    fast_end (cs := (planPrefix a 3).1) (bits := (planPrefix a 3).2.1)
      (covered := (planPrefix a 3).2.2.1) h0 (hb 3) (hm 3)
      (by rw [hc,plan_covers ha hs]) (by rw [hb',hl,plan_saturated ha hmin hsat])
  have he := keyStep_mem (keyStep_mem (keyStep_mem hh))
  obtain ⟨w,k,hk⟩ := keyRoot_mem he
  apply List.any_eq_true.mpr
  exact ⟨(attaching a,planList a,w,k),hk,by simp [planList]⟩

private def decodedLabel (cs : List Nat) (j : Nat) : Fin 5 :=
  if (wordAt (cs[0]?.getD 0)).testBit j then 0
  else if (wordAt (cs[1]?.getD 0)).testBit j then 1
  else if (wordAt (cs[2]?.getD 0)).testBit j then 2
  else if (wordAt (cs[3]?.getD 0)).testBit j then 3
  else 4

private def layoutBlocks (t : Bool) (cs : List Nat) : List Nat :=
  attachFrame 224 (if t then 0 else 4) ::
    (edges.zipIdx.map (fun (m,j) => attachFrame m (decodedLabel cs j)))

private theorem output_labelAt (a : Labels) :
    output a = projected.map (fun m => attachFrame m (labelAt a m)) := by
  have h : (fun m : {x // x ∈ projected} =>
      attachFrame m.val (a ⟨m.val,List.mem_toFinset.mpr m.property⟩)) =
      (fun m => attachFrame m.val (labelAt a m.val)) := by
    funext m
    change attachFrame m.val (a ⟨m.val,List.mem_toFinset.mpr m.property⟩) = _
    rw [show labelAt a m.val = a ⟨m.val,List.mem_toFinset.mpr m.property⟩ by simp [labelAt,m.property]]
  unfold output
  rw [h]
  exact List.attach_map_val (l := projected) (f := fun m => attachFrame m (labelAt a m))

private theorem decoded_plan {a : Labels} (ha : compatible a) (j : Nat) (hj : j < edges.length) :
    decodedLabel (planList a) j = labelAt a edges[j] := by
  unfold decodedLabel planList
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  simp only [plan_word_bit ha 0 j hj,plan_word_bit ha 1 j hj,plan_word_bit ha 2 j hj,plan_word_bit ha 3 j hj]
  generalize labelAt a edges[j] = x
  fin_cases x <;> decide

private theorem layout_output {a : Labels} (ha : compatible a) (hmin : minimalRank a) :
    layoutBlocks (attaching a) (planList a) = output a := by
  rw [output_labelAt,edges_data.2.1]
  have htr : (if attaching a then (0 : Fin 5) else 4) = labelAt a 224 := by
    have h := labelAt_line a soleTriple
    change labelAt a 224 = a soleTriple at h
    rw [h]
    rcases minimal_triple hmin with e | e <;> simp [attaching,e]
  simp only [layoutBlocks,List.map_cons,htr,List.cons.injEq,true_and]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < edges.length := by simpa using h2
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [decoded_plan ha i hi]

private theorem template_perm {r : Template} {xs : List Nat} (hp : r.blocks.Perm xs) :
    checkTemplate {r with blocks := xs} = checkTemplate r := by
  have hm : ∀ x, xs.contains x = r.blocks.contains x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact hp.mem_iff.symm
  have hbase := ((hp.append_left baseMasks).append_right r.extras).all_eq (f := r.colors.flatten.contains)
  have hneed (i : Nat) : needsBlock {r with blocks := xs} i = needsBlock r i := by
    simp only [needsBlock,hp.symm.any_eq]
  have htr (i : Nat) : tripleAt {r with blocks := xs} i = tripleAt r i := by
    simp only [tripleAt,hp.symm.any_eq]
  unfold checkTemplate
  simp only [hneed,hm,hbase,hp.symm.all_eq,eligible,htr]

private def checkRoute (rows : List Template) (s : Bool × List Nat × Nat × Nat) : Bool :=
  let (t,cs,w,k) := s
  match rows[k]? with
  | none => false
  | some r => (t == r.attached) && checkRelabel w &&
    decide (((layoutBlocks t cs).map (moveMask w)).Perm r.blocks)

private def identityWord : Nat := 0xba9876543210

private theorem moveMask_id {m : Nat} (hm : m < 4096) : moveMask identityWord m = m := by
  have hi : ∀ i : Point, i.val = pos identityWord i.val := by decide +kernel
  rw [moveMask_move (e := Equiv.refl Point) hi]
  change encode12 ((decode12 m).map (Function.Embedding.refl Point)) = m
  rw [Finset.map_refl]
  exact encode12_decode12 hm

private theorem layout_lt (t : Bool) (cs : List Nat) {m : Nat} (hm : m ∈ layoutBlocks t cs) :
    m < 4096 := by
  have hf : ∀ n ∈ 224 :: edges, ∀ k : Fin 5, attachFrame n k < 4096 := by decide +kernel
  rcases List.mem_cons.mp hm with rfl | h
  · exact hf _ List.mem_cons_self _
  · obtain ⟨⟨x,i⟩,hx,rfl⟩ := List.mem_map.mp h
    have he := List.mem_zipIdx' hx
    have hm : x ∈ edges := by rw [he.2]; exact List.getElem_mem he.1
    exact hf _ (List.mem_cons_of_mem _ hm) _

private def routeWords : List Nat := (routes.map (fun s => s.2.2.1)).eraseDups
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem routeWords_checked : routeWords.all checkRelabel = true := by decide +kernel

private def checkRouting (rows : List Template) (s : Bool × List Nat × Nat × Nat) : Bool :=
  let (t,cs,w,k) := s
  match rows[k]? with
  | none => false
  | some r => (t == r.attached) &&
      if w == identityWord then layoutBlocks t cs == r.blocks
      else decide (((layoutBlocks t cs).map (moveMask w)).Perm r.blocks)

private theorem checkRouting_sound {rows : List Template} {s : Bool × List Nat × Nat × Nat}
    (hs : s ∈ routes) (h : checkRouting rows s = true) : checkRoute rows s = true := by
  obtain ⟨t,cs,w,k⟩ := s
  have hv : w ∈ routeWords := List.mem_eraseDups.mpr (List.mem_map_of_mem hs)
  have hw := List.all_eq_true.mp routeWords_checked w hv
  cases hrow : rows[k]? with
  | none => simp [checkRouting,hrow] at h
  | some r =>
    simp only [checkRouting,hrow,Bool.and_eq_true] at h
    simp only [checkRoute,hrow,Bool.and_eq_true]
    refine ⟨⟨h.1,hw⟩,?_⟩
    by_cases hId : w = identityWord
    · subst w
      simp only [beq_self_eq_true,if_pos rfl] at h
      have hm : (layoutBlocks t cs).map (moveMask identityWord) = layoutBlocks t cs := by
        calc
          _ = (layoutBlocks t cs).map id :=
            List.map_congr_left (fun n hn => moveMask_id (layout_lt t cs hn))
          _ = _ := List.map_id _
      have eq : (layoutBlocks t cs).map (moveMask identityWord) = r.blocks :=
        hm.trans (beq_iff_eq.mp h.2)
      exact decide_eq_true (List.Perm.of_eq eq)
    · simpa only [beq_eq_false_iff_ne.mpr hId,Bool.false_eq_true,if_false] using h.2

private theorem route_sound {rows : List Template} {a b : Labels}
    (ha : extendsLabel a b) (hs : supports a)
    (hm : minimalRank b) (ht : rows.all checkTemplate = true)
    (hr : ∀ s ∈ routes, checkRoute rows s = true)
    (hl : lookup (attaching b) (planList b) = true) :
    ∃ cs, checkColors (output a) cs = true ∧ ∀ m ∈ cs.flatten, m < 4096 := by
  obtain ⟨w,k,hk⟩ := lookup_exists hl
  change (attaching b,planList b,w,k) ∈ routes at hk
  have hck := hr _ hk
  cases he : rows[k]? with
  | none => simp [checkRoute,he] at hck
  | some r =>
    simp only [checkRoute,he] at hck
    have hrow : r ∈ rows := by
      obtain ⟨hk,hval⟩ := List.getElem?_eq_some_iff.mp he
      exact hval ▸ List.getElem_mem hk
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hck
    obtain ⟨e,hp,_,_⟩ := of_checked_relabel hck.1.2
    have eq := hck.2
    rw [layout_output ha.1 hm] at eq
    have hfun : moveMask w = move e.points := funext (moveMask_move hp)
    rw [hfun] at eq
    have eq' := (relabel_output e b).trans eq
    let rt : Template := {r with blocks := output (relabel e b)}
    have hrt : checkTemplate rt = true := (template_perm eq'.symm).trans (List.all_eq_true.mp ht _ hrow)
    have htr : rt.attached = decide (relabel e b soleTriple ≠ 4) := by
      change r.attached = _
      rw [← hck.1.1,attaching]
      have htr : (relabel e b soleTriple ≠ 4) ↔ b soleTriple ≠ 4 := by
        rw [← e.triple,relabel_apply,relabel_not_none,e.triple]
      exact decide_eq_decide.mpr htr.symm
    obtain ⟨ws,hws,hwlt⟩ := template_finish hrt rfl htr
      (relabel_extends e ha) (relabel_support e hs)
    exact relabel_pull e hwlt hws

private theorem finish (rows : List Template)
    (hr : rows.all checkTemplate = true)
    (hroutes : ∀ s ∈ routes, checkRoute rows s = true)
    (him : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true)
    (hfirst : ∀ t, (firstCols t).all (fastFirst t) = true) :
    ColorRange 19 19 := by
  intro i hlo hhi f hf
  have hi : i = 19 := by omega
  subst i
  let a : Labels := fun m => f m.val
  obtain ⟨b,hab,hb⟩ := maximal a (valid_compatible f hf)
  have ha := valid_support f hf
  have hs : supports b := by
    intro j hj
    obtain ⟨m,hm,hbit⟩ := ha j hj
    exact ⟨m,by rwa [hab.2.1 m hm],hbit⟩
  obtain ⟨e,he⟩ := least_relabel b
  have hab' := relabel_extends e hab
  have hs' := relabel_support e hs
  have hb' := relabel_sat e hb
  obtain ⟨cs,hcs,hlt⟩ := route_sound hab' (relabel_support e ha) he hr hroutes
    (plan_lookup hab'.1 he hs' hb' him hfirst)
  obtain ⟨ds,hds,_⟩ := relabel_pull e hlt hcs
  exact ⟨ds,by simpa only [a,output_label] using hds⟩



private def unpackMasks : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w =>
    if w == 0 then []
    else
      let m := w &&& 4095
      let tail := unpackMasks n (w >>> 12)
      if m == 0 then tail else m :: tail

private def decodeTemplate (t : Bool) (bs extra : Nat) (colors : List Nat) : Template :=
  ⟨t, [], unpackMasks 19 bs, unpackMasks 19 extra, colors.map (unpackMasks 7)⟩
private def rows0 : List Template :=
[
  decodeTemplate false 0xc00a006009005003018804802801808404412401408214202201200e0 0x408208108204044024082042022081090050030 [0x30c0028014000f, 0xa005000e0011, 0x204880441120012, 0x408180240821014, 0x82301840420018, 0x50900480220, 0x108044022090600, 0x208024042081],
  decodeTemplate false 0xc00a006019015003008804802801808404402401408204202201200e0 0x808208108104084044082042022021090050030 [0x30a0048014000f, 0xc003000e0011, 0x84901440220012, 0x82601840120014, 0x180240820018, 0x808104050280420, 0x208042021090500, 0x108044022880],
  decodeTemplate false 0xc00a006009005003008804802821818404402411428224212201200e0 0x88048028104044024402801090050030 [0x3030088044000f, 0xa005000e0011, 0x480241120012, 0x88c00142220014, 0x104282840421018, 0x50600181822, 0x48024402090900, 0x28044801],
  decodeTemplate false 0xc00a006009005003008804802821818404422411408224212201200e0 0x808048028084044024102801090050030 [0x3060088014000f, 0xa005000e0011, 0x84c00241120012, 0x808181442220014, 0x282840421018, 0x50300480822, 0x48024090900, 0x28044102801],
  decodeTemplate false 0xc00a006009005003028804802801818404422411408224212201200e0 0x108048028084044024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x108280840421012, 0x181442220014, 0x84500241822018, 0x50600880120, 0x48024090900, 0x28044082801],
  decodeTemplate false 0xc00a006009005003028804822801818424402411408204212201200e0 0x408108048084044024022801090050030 [0x3090028044000f, 0xa005000e0011, 0x408880241120012, 0x181842220014, 0x482140820018, 0x84050302421, 0x108044022801090600, 0x48024c00],
  decodeTemplate false 0xc00a006009025003008804802801818404422411408204212221200e0 0x208048028104044024082801090050030 [0x3050028084000f, 0x6009020e0011, 0x480241120012, 0x208181442820014, 0x880140222018, 0x104082050a00421, 0x48024090c00300, 0x28044801],
  decodeTemplate false 0xc00a006009025003008804802821818404422411408204212201200e0 0x808208048084044024022801090050030 [0x3060088014000f, 0x2089020e0011, 0x84c00241120012, 0x808181442220014, 0x282840421018, 0x50300480820, 0x44022090a00500, 0x48024801],
  decodeTemplate false 0xc00a006029025003008804802801818404402411408204212201200e0 0x208108048084044024022801090050030 [0x30c0028014000f, 0x2089020e0011, 0x480241120012, 0x181840220014, 0x44300880421018, 0x108084050602820, 0x22090a00440, 0x48024801500],
  decodeTemplate false 0xc00a006009005023018804802801808424412401408214202221200e0 0x208048028104044024082081090050030 [0x30c0028014000f, 0xa005020e0011, 0x180240821012, 0x28301480842014, 0x104880441222018, 0x81050600120, 0x208044090900420, 0x48024082],
  decodeTemplate false 0xc00a006009005023018804802821808424412401408214202201200e0 0x108088048404044024022081090050030 [0x3090048024000f, 0xa005020e0011, 0x180441220012, 0x88301842420014, 0x404282140821018, 0x50600880120, 0x108044022090c00, 0x48024081],
  decodeTemplate false 0xc00a006009005023018824802801808404412421408214202201200e0 0x208108048084044024022081090050030 [0x3060018084000f, 0xa005020e0011, 0x280441120012, 0x108480242821014, 0x882140220018, 0x84022050c00301, 0x208044090900420, 0x48024081]
]

private def rows12 : List Template :=
[
  decodeTemplate false 0xc00a006029025003018804802801808404412401408214202201200e0 0x108088048204044024022081090050030 [0x30c0018024000f, 0x2049020e0011, 0x280441120012, 0x88602140821014, 0x22301480840018, 0x50500880220, 0x108044090a00420, 0x48024081],
  decodeTemplate false 0xc02a006009005003018804802801808404412401428214202221200e0 0x208048028104044024082081090050030 [0x3018024000f, 0x208104c020e0011, 0x280441120012, 0x480142821014, 0x81500840222018, 0x50301880420, 0x48024090600900, 0x28044082a00],
  decodeTemplate false 0xc02a006009005003018804802801828404412401408214202221200e0 0x208108028084044024042081090050030 [0x3028014000f, 0x108c020e0011, 0x84301840420012, 0x182240821014, 0x880441222018, 0x50a00480120, 0x208024042090500, 0x28044081600900],
  decodeTemplate false 0xc00a026019015023008804802801808404402401408204202201200e0 0x408208048104084044022021090050030 [0x30c0018024000f, 0x2085020e0011, 0x84901440220012, 0x21a02480140014, 0x44601880120018, 0x408104050280820, 0x90300840420, 0x48022],
  decodeTemplate false 0xc00a006009005003008804842821818444402411428224212201240e0 0x88048028204402801090050030 [0x3030088044000f, 0xa005000e0011, 0x28900484241012, 0x88142421014, 0xc00282124018, 0x50600181822, 0x402090844220, 0x48204801],
  decodeTemplate false 0xc00a006009005003008804842821818444402411428224212241200e0 0x88048028104402801090050030 [0x3030088044000f, 0x6009000e0011, 0x48c00181224012, 0x88a00142421014, 0x282844120018, 0x50484822, 0x28090500241, 0x104402801],
  decodeTemplate false 0xc00a006009005003048804842821818444402411428224212201200e0 0x408048028024402801090050030 [0x3090044000f, 0xc003040e0011, 0x484241120012, 0x408880142220014, 0x282844421018, 0x50600181822, 0x48024090a00500, 0x28402801],
  decodeTemplate false 0xc00a006009005043008804802821818444402411428224212241200e0 0x88048028084402801090050030 [0x3030088044000f, 0x6009000e0011, 0x48c00181224012, 0x88a00142421014, 0x282844120018, 0x50480822, 0x28090504241, 0x84402801],
  decodeTemplate false 0xc00a006009005043008844802821818404402411428224212241200e0 0x88048028044402801090050030 [0x3030048084000f, 0xa005040e0011, 0x884241120012, 0x88142421014, 0x900282440018, 0x50600181822, 0x48090c00224, 0x28044402801],
  decodeTemplate false 0xc00a006049045003008804802821818404402411428224212201200e0 0x88048028024402801090050030 [0x3030088044000f, 0x4029040e0011, 0x480241120012, 0x88c00142220014, 0x282840421018, 0x50604181822, 0x48024090a00500, 0x28801],
  decodeTemplate false 0xc04a006009005003008804802821818404402411428224212201240e0 0x408048028044402801090050030 [0x3090044000f, 0xc043000e0011, 0x480241124012, 0x408880142220014, 0x282840421018, 0x50600181822, 0x28044090a00500, 0x48402801],
  decodeTemplate false 0xc04a006009005003048804802821818404402411428224212201200e0 0x208088028024402801090050030 [0x3088044000f, 0x4023040e0011, 0x88c04241120012, 0x801480142220014, 0x900282421018, 0x50600181822, 0x208024090500840, 0x28a00]
]

private def rows24 : List Template :=
[
  decodeTemplate false 0xc00a006009005003008804842821818404422411448244212201220e0 0x88048028204802801090050030 [0x3060084000f, 0xc003000e0011, 0x880144220012, 0x28a00181442014, 0x801484122018, 0x50500282824, 0x48204090900421, 0x88802241],
  decodeTemplate false 0xc00a006009005003048804842821818404422411408244212201220e0 0x88048028044802801090050030 [0x3060088014000f, 0xc003040e0011, 0x88500241824012, 0x28a00181442014, 0x282840421018, 0x801050484122, 0x44090900220, 0x48802],
  decodeTemplate false 0xc00a006009005003048844802821818404422411408204212201220e0 0x88048028024802801090050030 [0x30a0048014000f, 0xc003040e0011, 0x28500884241012, 0x181442820014, 0x282840421018, 0x88801050600122, 0x48090900220, 0x24802],
  decodeTemplate false 0xc00a006009045003008804842821818404422411408204212241220e0 0x108088028044802801090050030 [0x3060088014000f, 0xc003000e0011, 0x181840224012, 0x88442820014, 0x904282421018, 0x50a00484122, 0x28802090500241, 0x108044801],
  decodeTemplate false 0xc00a006049045003008804802821818404422411408204212201220e0 0x88048028024802801090050030 [0x3030048084000f, 0x8026040e0011, 0x88500241820012, 0x28a00181442014, 0x904282421018, 0x50880122, 0x90c00140220, 0x48024801],
  decodeTemplate false 0xc00a006009005003048804842821818444422411408224212201200e0 0x88048028024102801090050030 [0x3060088014000f, 0xc003040e0011, 0x484241120012, 0x28a00181442014, 0x282844421018, 0x88050500822, 0x48090900220, 0x24102801],
  decodeTemplate false 0xc00a006009005003048844802821818404422411408224212201200e0 0x88048028024102801090050030 [0x30a0048014000f, 0xc003040e0011, 0x884241120012, 0x181442220014, 0x282840421018, 0x88050500822, 0x48024090600900, 0x28102801],
  decodeTemplate false 0xc00a006009005043008804802821818444422411408224212241200e0 0x88048028084102801090050030 [0x30a0048014000f, 0xc003000e0011, 0x48181224012, 0x880442120014, 0x282844421018, 0x88050504822, 0x28090900241, 0x84102801600],
  decodeTemplate false 0xc00a006009005043008844802821818404422411408224212241200e0 0x88048028044102801090050030 [0x3030048084000f, 0xa005040e0011, 0x884241120012, 0x28181442014, 0x44900282421018, 0x88050600822, 0x90c00140224, 0x48102801],
  decodeTemplate false 0xc00a006009045003008804842821818404422411408224212241200e0 0x108088028044102801090050030 [0x3060088014000f, 0xc003000e0011, 0x181840224012, 0x88a00442120014, 0x904282421018, 0x108050484822, 0x28090500241, 0x44102801],
  decodeTemplate false 0xc00a006049005003008804802821818444422411408224212201240e0 0x88048028084102801090050030 [0x3088014000f, 0x6049000e0011, 0x88c00241124012, 0x181442220014, 0x282844421018, 0x50300480822, 0x28090a00500, 0x48084102801],
  decodeTemplate false 0xc00a006049005003008844802821818404422411408224212201240e0 0x88048028044102801090050030 [0x30a0048014000f, 0x6049000e0011, 0x48300884421012, 0x181442220014, 0x282840124018, 0x88050500822, 0x28102090c00241, 0x44801]
]

private def rows36 : List Template :=
[
  decodeTemplate false 0xc00a006049045003008804802821818404422411408224212201200e0 0x208088028024102801090050030 [0x3050088000f, 0x2089040e0011, 0x88c00241120012, 0x181442220014, 0x282840421018, 0x50300480822, 0x24090a00140, 0x28102801604],
  decodeTemplate false 0xc00a046009005043008804802821818404422411408224212201200e0 0x408088028024102801090050030 [0x3030048084000f, 0x408102a040e0011, 0x880241120012, 0x181442220014, 0x900282421018, 0x88050504822, 0x24801090600140, 0x28c00],
  decodeTemplate false 0xc04a006009005003048804802821818404422411408224212201200e0 0x88048028024102801090050030 [0x3060088014000f, 0xa005000e0011, 0x88c04241120012, 0x181442220014, 0x282840421018, 0x50304480822, 0x48024090900, 0x28102801],
  decodeTemplate false 0xc00a006009005043028804802801818444422411408224212241200e0 0x108048028084082801090050030 [0x3060088014000f, 0xc003020e0011, 0x108280844421012, 0x28a00181442014, 0x84241822018, 0x50900480224, 0x48801090120, 0x82504],
  decodeTemplate false 0xc00a006009005043028804802841818444422411408224212201200e0 0x208048028024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x181844220012, 0x208880442120014, 0x504241822018, 0x50900284421, 0x48024801090600, 0x28082],
  decodeTemplate false 0xc00a006009005043028844802801818404422411408224212241200e0 0x108048028044082801090050030 [0x30c0028014000f, 0x3020e0011, 0x48884421012, 0x28a00181442014, 0x504241822018, 0x50900480224, 0x90600840120, 0x108044082801],
  decodeTemplate false 0xc00a006009045003028804802841818404422411408224212201200e0 0x108048028024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x108284840421012, 0x181442220014, 0x500241822018, 0x50600880120, 0x28090904, 0x48024082801],
  decodeTemplate false 0xc00a006009045003028804842801818404422411408224212241200e0 0x108088028044082801090050030 [0x30c0028014000f, 0xa005000e0011, 0x181840224012, 0x880442120014, 0x484241822018, 0x88050302421, 0x28090600904, 0x108044082801],
  decodeTemplate false 0xc00a006049005003028804802801818444422411408224212201240e0 0x108048028084082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x108280844421012, 0x181442220014, 0x84500241822018, 0x50880124, 0x28090604900, 0x48082801],
  decodeTemplate false 0xc00a006049005003028844802801818404422411448224212201200e0 0x88048028024082801090050030 [0x3090048000f, 0xc003020e0011, 0x280144421012, 0x28a00181442014, 0x884241120018, 0x88050604822, 0x90500840220, 0x48024082801],
  decodeTemplate false 0xc00a006049045003028804802801818404422411408224212201200e0 0x108048028024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x48904280421012, 0x181442220014, 0x500241822018, 0x50604880120, 0x108024090840, 0x28082801],
  decodeTemplate false 0xc00a046009005003028804842801818404422411408224212201240e0 0x108048028044082801090050030 [0x3050028084000f, 0x6009000e0011, 0x880241124012, 0x181442220014, 0x484140822018, 0x108082050a04421, 0x28044090c00302, 0x48801]
]

private def rows48 : List Template :=
[
  decodeTemplate false 0xc00a046009005003028804842801818404422411448224212201200e0 0x208048028024082801090050030 [0x3050028084000f, 0xc003020e0011, 0x208880144421012, 0x181442220014, 0x484241822018, 0x82050a04120, 0x48024090600900, 0x28801],
  decodeTemplate false 0xc00a046009005043028804802801818404422411408224212201200e0 0x108048028024082801090050030 [0x3048084000f, 0xc003020e0011, 0x48900280421012, 0x181442220014, 0x504241822018, 0x50600880120, 0x28090a04140, 0x108024082801],
  decodeTemplate false 0xc04a006009005003028804802801818404422411448224212241200e0 0x108048028084082801090050030 [0x3050028084000f, 0xc043020e0011, 0x880144421012, 0x108480241822014, 0x181442224018, 0x82050a00120, 0x28090600900, 0x48084801],
  decodeTemplate false 0xc04a006009005003028804802841818404422411408224212201240e0 0x208048028044082801090050030 [0x3048084000f, 0xc043020e0011, 0x880241124012, 0x181442220014, 0x284140822018, 0x208082050900421, 0x28044090a00500, 0x48801600],
  decodeTemplate false 0xc04a006009005003028804802841818404422411448224212201200e0 0x108048028024082801090050030 [0x3060084000f, 0xc043020e0011, 0x880144421012, 0x108480241822014, 0x801284442120018, 0x50181220, 0x48024090900, 0x28082a00500],
  decodeTemplate false 0xc00a006009045003028804842801818424402411408204212241200e0 0x108088028044022801090050030 [0x3060088014000f, 0x9040e0011, 0x484241120012, 0x108280842421014, 0xc00181224018, 0x88050302820, 0x22090a00440, 0x28044801500],
  decodeTemplate false 0xc00a046009005003028804842801818424402411408204212201240e0 0x108088028044022801090050030 [0x30c0028014000f, 0xa045000e0011, 0x108484241820012, 0x181842220014, 0x880440124018, 0x88050302421, 0x44022090600900, 0x28801],
  decodeTemplate false 0xc00a046009005003028804842801818424402411448204212201200e0 0x108088048024022801090050030 [0x3090028044000f, 0xa045000e0011, 0x880144421012, 0x181842220014, 0x484241120018, 0x88024050c00302, 0x48090600820, 0x108022801],
  decodeTemplate false 0xc00a006009005043028804822841818424402411408244212201200e0 0x88048028044022801090050030 [0x3088044000f, 0xc003020e0011, 0x284140421012, 0x28600181842014, 0x482241824018, 0x88050a00120, 0x48801090504220, 0x44022900],
  decodeTemplate false 0xc00a006009005043028844822801818424402411408204212241200e0 0x108088028044022801090050030 [0x30c0028014000f, 0xa005040e0011, 0x884241120012, 0x28600181842014, 0x900482224018, 0x88050302421, 0x108090440820, 0x44022801],
  decodeTemplate false 0xc00a006009045003028804822801818424442411408204212241200e0 0x208048028084022801090050030 [0x30c0028014000f, 0x6009040e0011, 0x208181444820012, 0x482241120014, 0x500842224018, 0x50302880421, 0x48022090a00, 0x28084801],
  decodeTemplate false 0xc00a006009045003028804822841818424442411408204212201200e0 0x108088048024022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181444820012, 0x482241120014, 0x284842421018, 0x88050904220, 0x48022090a00500, 0x108024801]
]

private def rows60 : List Template :=
[
  decodeTemplate false 0xc00a006049045003028804822801818424402411408204212201200e0 0x208108088044022801090050030 [0x30c0028014000f, 0x1086040e0011, 0x88500241820012, 0x181842220014, 0x904482018, 0x50302880421, 0x90a00440120, 0x208044022801],
  decodeTemplate false 0xc00a046009005003028804822801818424402411448204212201200e0 0x108088048024022801090050030 [0x3090028044000f, 0xa045000e0011, 0x880241120012, 0x181842220014, 0x482144820018, 0x88050302421, 0x48022801090600, 0x108024c00],
  decodeTemplate false 0xc00a046009005003028804822801818424442411408204212201240e0 0x88048028084022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181444820012, 0x280842421014, 0x482241124018, 0x88022050a04500, 0x48090900220, 0x28084801],
  decodeTemplate false 0xc00a046009005043028804822801818424402411408204212201200e0 0x108088048044022801090050030 [0x3090028044000f, 0x5040e0011, 0x88c00241120012, 0x181842220014, 0xa04482140018, 0x50302880421, 0x108044090600820, 0x48022801],
  decodeTemplate false 0xc04a006009005003028804822801818424402411448204212241200e0 0x88048028084022801090050030 [0x3088044000f, 0xc043020e0011, 0x88a00144421012, 0x482241120014, 0x181842224018, 0x50500280820, 0x48022090600900, 0x28084801],
  decodeTemplate false 0xc04a006009005003028804822841818424402411408204212201240e0 0x88048028044022801090050030 [0x3060088014000f, 0xc043020e0011, 0x48900284421012, 0x181842220014, 0x482241124018, 0x88050500820, 0x22090a00440, 0x28044801],
  decodeTemplate false 0xc04a006009005003028804822841818424402411448204212201200e0 0x208088048024022801090050030 [0x3088044000f, 0xc043020e0011, 0x88600144820012, 0x482241120014, 0x284842421018, 0x22050a00181, 0x48801090500220, 0x208024900],
  decodeTemplate false 0xc00a046009025003008804842801818404422411408204212221240e0 0x108048028044082801090050030 [0x3050028084000f, 0x6009020e0011, 0x880241124012, 0x181442820014, 0x801484140222018, 0x108082050a04421, 0x28044090c00300, 0x48],
  decodeTemplate false 0xc00a046009025003008804842801818404422411448204212221200e0 0x208108048024082801090050030 [0x3030084000f, 0xa045000e0011, 0x280144421012, 0x208181442820014, 0x902484241018, 0x108050880222, 0x48801090600120, 0x24082c00],
  decodeTemplate false 0xc00a046009025043008804802801818404422411408204212221200e0 0x108048028024082801090050030 [0x3028084000f, 0x6009020e0011, 0x480241120012, 0x181442820014, 0x880140222018, 0x108082050a04421, 0x28801090504, 0x48024c00300],
  decodeTemplate false 0xc00a046009025003008804802821818404442411408204212201240e0 0x108048028084022801090050030 [0x3060088014000f, 0xa045000e0011, 0x181444820012, 0x108282840421014, 0x480241124018, 0x84050902220, 0x48022090c00300, 0x28801],
  decodeTemplate false 0xc00a046009025003008804842821818404422411448204212201200e0 0x208088048024022801090050030 [0x3030084000f, 0xa045000e0011, 0x208880144421012, 0x181442220014, 0x484241820018, 0x50c00282120, 0x48024090600902, 0x88022801]
]

private def rows72 : List Template :=
[
  decodeTemplate false 0xc00a046009025043008804802821818404422411408204212201200e0 0x108088048024022801090050030 [0x3060088014000f, 0x9020e0011, 0x88504241820012, 0x181442220014, 0x282840421018, 0x50a04480120, 0x48022090c00300, 0x108024801],
  decodeTemplate false 0xc04a006009025003008804802821818404422411448204212241200e0 0x108048028084022801090050030 [0x3030048084000f, 0xa005000e0011, 0x880144421012, 0x28902241014, 0x181442224018, 0x50c04282120, 0x48090600820, 0x108084022801],
  decodeTemplate false 0xc04a006009025003048804802821818404422411408204212201200e0 0x108088048024022801090050030 [0x3060088014000f, 0x9020e0011, 0x88c04241120012, 0x181442220014, 0x282840421018, 0x50304480820, 0x48022090a00500, 0x108024801],
  decodeTemplate false 0xc00a046029025043008804802801818404402411408204212201200e0 0x108088048024022801090050030 [0x3030088044000f, 0x5040e0011, 0x88c00241120012, 0x48602181820014, 0x902280421018, 0x108022050a04480, 0x801090140220, 0x24840],
  decodeTemplate false 0xc00a006049005023018844802801808424402401408204212221240e0 0x108088028044082041090050030 [0x30c0018024000f, 0xa005020e0011, 0x280440124012, 0x88842421014, 0x884140222018, 0x50301480820, 0x28041090604900, 0x108044082],
  decodeTemplate false 0xc00a006049005023018844802801808424402401448204212221200e0 0x108048028024082041090050030 [0x30c0018024000f, 0xa005020e0011, 0x280144421012, 0x28301480842014, 0x884440222018, 0x82050604120, 0x108041090820, 0x48024900],
  decodeTemplate false 0xc00a006049005023018844802821808424402401448204212201200e0 0x108088048024022041090050030 [0x30c0018024000f, 0x6049000e0011, 0x88a00144421012, 0x480842120014, 0x41502884220018, 0x108050282820, 0x22090301440, 0x48024],
  decodeTemplate false 0xc00a006009045023018804802801808424412441408214242221200e0 0x108048028084082081110050030 [0x30a0048014000f, 0x28502880244011, 0xc003010e0012, 0x81600842120014, 0x180441222018, 0x108050280424, 0x48084110821, 0x82904],
  decodeTemplate false 0xc00a006009045023018804802841808424412401408214242221200e0 0x208108028044082081090050030 [0x30c0018024000f, 0xa005020e0011, 0x284140821012, 0x208480842120014, 0x880441222018, 0x82050301424, 0x28090600904, 0x108044081],
  decodeTemplate false 0xc00a006049005023018844802801808424412401408214202221240e0 0x108048028044082081090050030 [0x30c0018024000f, 0xa005020e0011, 0x280441124012, 0x28301480842014, 0x884140222018, 0x108082050604821, 0x44090900420, 0x48081],
  decodeTemplate false 0xc00a006049045023018804802801808424412401408214202221200e0 0x108048028024082081090050030 [0x30c0028014000f, 0xa005020e0011, 0x48604180821012, 0x28301480842014, 0x880441222018, 0x81050120, 0x90904240420, 0x108024082],
  decodeTemplate false 0xc00a046009005023018804802801808424412401448214242221200e0 0x108048028084082081110050030 [0x30c0018024000f, 0x880144222011, 0x280441120012, 0x28301480842014, 0xa045020e0018, 0x81050900424, 0x48082110600821, 0x108084]
]

private def rows84 : List Template :=
[
  decodeTemplate false 0xc00a046009005023018804802801848424412401408214242221200e0 0x108048028044082081090050030 [0x30c0028014000f, 0xa045020e0011, 0x48301880424012, 0x480842120014, 0x184441222018, 0x108082050600821, 0x28090900240, 0x44081],
  decodeTemplate false 0xc00a046009005023018804842801808424412401408214202221240e0 0x108048028044082081090050030 [0x3088024000f, 0xa045020e0011, 0x280441124012, 0x180842420014, 0x484140222018, 0x108082050600821, 0x28044090c00301, 0x48081900],
  decodeTemplate false 0xc00a046009005023018804842801808424412401448214202221200e0 0x208108048024082081090050030 [0x30c0018024000f, 0xa045020e0011, 0x280144821012, 0x108880441222014, 0x301484842018, 0x208081050900420, 0x48090600120, 0x24082],
  decodeTemplate false 0xc00a006009045023018804842821808424412401408214202241200e0 0x108088028044022081090050030 [0x30c0018024000f, 0x6009040e0011, 0x484140821012, 0x88301842420014, 0x282441120018, 0x50502880224, 0x108044022090a00, 0x28081],
  decodeTemplate false 0xc00a006049005023018844802821808424412401408214202201240e0 0x108088028044022081090050030 [0x30a0048014000f, 0x5020e0011, 0x108884441220012, 0x88301842420014, 0xc00282124018, 0x50604180821, 0x22090900240, 0x28044081],
  decodeTemplate false 0xc00a006049045023018804802821808424412401408214202201200e0 0x88048028044022081090050030 [0x30c0018024000f, 0xa005020e0011, 0x88904441220012, 0x28301480842014, 0x282140821018, 0x50604880120, 0x44090420, 0x48022081],
  decodeTemplate false 0xc00a046009005023018804802821848424412401408214242201200e0 0x108088028044022081090050030 [0x3060088014000f, 0xa045020e0011, 0x184441220012, 0x28301480842014, 0x900282424018, 0x88050821, 0x90c00240120, 0x108044022081],
  decodeTemplate false 0xc00a046009005023018804842821808424412401408214202201240e0 0x108088028044022081090050030 [0x3060088014000f, 0xa045020e0011, 0x108484240821012, 0x180842220014, 0x282441124018, 0x88022050c00301, 0x44090900420, 0x28081],
  decodeTemplate false 0xc00a046009005023018804842821808424412401448214202201200e0 0x208088048024022081090050030 [0x30c0018024000f, 0xa045020e0011, 0x208880144420012, 0x282441120014, 0x484842220018, 0x88050600821, 0x48022090301, 0x24081900],
  decodeTemplate false 0xc04a006009005023018804802821808424412401448214202241200e0 0x208108028084022081090050030 [0x30a0018000f, 0x2085020e0011, 0x480144821012, 0x282441120014, 0x81842224018, 0x50301880420, 0x108022090c04240, 0x28084600900],
  decodeTemplate false 0xc04a006009005023018804802821848424412401408214202241200e0 0x108088028044022081090050030 [0x30a0048014000f, 0x108c040e0011, 0x184240821012, 0x88301842420014, 0x282441120018, 0x50502880224, 0x44022090600900, 0x28081],
  decodeTemplate false 0xc00a006009045023018824842801808404412421408214202241200e0 0x88048028044022081090050030 [0x30c0028014000f, 0xa005020e0011, 0x28301484840012, 0x180242821014, 0x882441224018, 0x81050600120, 0x48090904420, 0x88044022]
]

private def rows96 : List Template :=
[
  decodeTemplate false 0xc00a006049045023018824802801808404412421408214202201200e0 0x208088048044022081090050030 [0x3028084000f, 0xa005020e0011, 0x88904441220012, 0x180242821014, 0x604882140018, 0x22050301480, 0x208044090c00120, 0x48081420],
  decodeTemplate false 0xc00a046009005023018824842801808404412421408214202201240e0 0x88048028044022081090050030 [0x30c0028014000f, 0x6009000e0011, 0x28301484840012, 0x180242821014, 0x882441124018, 0x81050502220, 0x48090a04420, 0x88044022],
  decodeTemplate false 0xc00a046029025043018804802801808404412401408214202201200e0 0x108088048024022081090050030 [0x30c0028014000f, 0x5040e0011, 0x88a04441120012, 0x48602180821014, 0x22301480840018, 0x81050902220, 0x108090240420, 0x24880],
  decodeTemplate false 0xc04a006029025003018804802801808404412401448214202241200e0 0x108048028084022081090050030 [0x30a0018000f, 0x1086020e0011, 0x480144821012, 0x28902280441014, 0x81500840224018, 0x50301880420, 0x90c04240120, 0x48084022],
  decodeTemplate false 0xc04a006029025003018804802801808404412441408214202201240e0 0x108048028084022081090050030 [0x3028014000f, 0x108c040e0011, 0x480244821012, 0x180441220014, 0x81602840124018, 0x50301880420, 0x28090902, 0x48084022a00500],
  decodeTemplate false 0xc04a006029025003018804802801848404412401408214202241200e0 0x208048028044082081090050030 [0x3028014000f, 0xa005000e0011, 0x184240821012, 0x82301840420014, 0x880441224018, 0x208081050c04120, 0x28044090602, 0x48902480],
  decodeTemplate false 0xc04a006029025003018804802801848404412441408214202201200e0 0x108088048024042081090050030 [0x30a0048014000f, 0x9020e0011, 0x88500244821012, 0x280441120014, 0x602184840018, 0x50301880420, 0x108042090c04220, 0x48024081],
  decodeTemplate false 0xc04a026019015023048804802801808404402401408204202201200e0 0x108088048044022021090050030 [0x3048014000f, 0x3040e0011, 0x44901280420012, 0x88502840220014, 0xa02440120018, 0x50601180820, 0x108021090c04240, 0x48022880],
  decodeTemplate false 0xc08a006009005003088844822801808404402441418224202211240e0 0x28404042081090050030 [0x3090028044000f, 0x4043080e0011, 0xc08180244012, 0x600141822014, 0x42500884221018, 0x50a00482124, 0x90840420, 0x28081],
  decodeTemplate false 0xc08a006009005003048844822801808404402481418224242211280e0 0x88044042081090050030 [0x30a0018044000f, 0xc083040e0011, 0x81900248424012, 0x482840128014, 0x280141822018, 0x50500884221, 0x42090600, 0x88044],
  decodeTemplate false 0xc08a006009005003048844822801888404402481418224242211200e0 0x28044042081090050030 [0x3050028084000f, 0xc083040e0011, 0x884248120012, 0x188440221014, 0xa00482141018, 0x81050900424, 0x44090600822, 0x28042],
  decodeTemplate false 0xc08a006009005003048844822801888404442481418224202211200e0 0x28024042081090050030 [0x3050028084000f, 0xc083040e0011, 0x884248120012, 0x600188822014, 0x900444221018, 0x24050a00482, 0x90141420, 0x28042081]
]

private def rows108 : List Template :=
[
  decodeTemplate false 0xc08a006009005043088844822801808404402441418224202211200e0 0x48024042081090050030 [0x3090028044000f, 0xa005040e0011, 0xc08180244012, 0x482840221014, 0x884141420018, 0x81050308822, 0x42090600120, 0x48024],
  decodeTemplate false 0xc08a006009005003048844822801888404402421418204242211220e0 0x28044802081090050030 [0x3090028044000f, 0xc083040e0011, 0xa00141424012, 0x188242820014, 0x482840221018, 0x50600884122, 0x28044802090500, 0x81],
  decodeTemplate false 0xc08a006009005003048844822881808404402421418204242211220e0 0x28044802081090050030 [0x30a0018044000f, 0xc083040e0011, 0x288141424012, 0x81500242820014, 0x482840221018, 0x50600884122, 0x28044090900, 0x802],
  decodeTemplate false 0xc08a006009005043008844822801888404402421418204202211220e0 0x48024802081090050030 [0x3090028044000f, 0xa005040e0011, 0x188840221012, 0x81c08242014, 0x482141820018, 0x50600884122, 0x48802090300420, 0x24],
  decodeTemplate false 0xc08a006009005043008844822881808404402421418204202211220e0 0x48024802081090050030 [0x3090044000f, 0xa005040e0011, 0x288141420012, 0xc08180242014, 0x482840221018, 0x50600884122, 0x48090300820, 0x24802081],
  decodeTemplate false 0xc08a006009005043088844822801808404402421418204202211220e0 0x28024802081090050030 [0x3090028044000f, 0xa005040e0011, 0x308884420012, 0x180242820014, 0x482840221018, 0x81050c08122, 0x24802090600141, 0x28],
  decodeTemplate false 0xc08a006009005003008844822801888404442421418224202211240e0 0x28204102081090050030 [0x3050028084000f, 0xc083000e0011, 0x884141420012, 0x188242014, 0xa00482124018, 0x81050600822, 0x90900444221, 0x28204102],
  decodeTemplate false 0xc08a006009005003088844822801808404442421418224202211240e0 0x28204102081090050030 [0x3050028084000f, 0x3080e0011, 0x884141420012, 0xc08180242014, 0xa00482124018, 0x81050600822, 0x90900444221, 0x28204102],
  decodeTemplate false 0xc08a006009005003048844822801888404402421418224242211200e0 0x28044102081090050030 [0x3090028044000f, 0xc083040e0011, 0x500884221012, 0x81242120014, 0xa00482141018, 0x50600188822, 0x102090840424, 0x28044],
  decodeTemplate false 0xc08a006009005003048844822881808404402421418224242211280e0 0x48044102081090050030 [0x30a0018044000f, 0xc083040e0011, 0x288141424012, 0x81242128014, 0x482840221018, 0x102050600884, 0x44090500822, 0x48900],
  decodeTemplate false 0xc08a006009005003048844822801888404442421418224202211200e0 0x48024102081090050030 [0x3050028084000f, 0xc083040e0011, 0x884141420012, 0x188242014, 0x900482221018, 0x81050600822, 0x90a00444120, 0x48024102],
  decodeTemplate false 0xc08a006009005003048844822881808404442421418224202211280e0 0x48024102081090050030 [0x3060018084000f, 0xc083040e0011, 0x900288444012, 0x81242128014, 0x482221018, 0x102050884420, 0x90141822, 0x48024a00500]
]

private def rows120 : List Template :=
[
  decodeTemplate false 0xc08a006009005043008844822801888404402421418224202211200e0 0x28024102081090050030 [0x3090028044000f, 0xc083000e0011, 0x28600884141012, 0x188242420014, 0x482840221018, 0x81050504822, 0x90a00120, 0x24102],
  decodeTemplate false 0xc08a006009005043008844822881808404402421418224202211280e0 0x48024102081090050030 [0x30a0018044000f, 0xc083000e0011, 0x288141420012, 0x81242128014, 0x482840221018, 0x102050600884, 0x48090504822, 0x24900],
  decodeTemplate false 0xc08a006009005043088844822801808404402421418224202211200e0 0x28024102081090050030 [0x3090028044000f, 0x3080e0011, 0x884221012, 0x180242420014, 0x24a00482141018, 0x81050504822, 0x90c08120, 0x28102600840],
  decodeTemplate false 0xc08a006049005003008844822881808404402421418224202211280e0 0x48024102081090050030 [0x30a0018044000f, 0xc083000e0011, 0x288141420012, 0x81242128014, 0x900482221018, 0x50500884, 0x48090604822, 0x24102840],
  decodeTemplate false 0xc08a006049005003008844822801888404402421418224202211240e0 0x28044102081090050030 [0x3090028044000f, 0xc083000e0011, 0x500884221012, 0x188242420014, 0x482840124018, 0x81050604822, 0x28090a00141, 0x44102],
  decodeTemplate false 0xc08a006049005003008844822881808404402421418224202211240e0 0x28044102081090050030 [0x3030044000f, 0x6049000e0011, 0x500884221012, 0xc08180242014, 0x482840124018, 0x50288822, 0x90a00141420, 0x28044102081],
  decodeTemplate false 0xc08a006049005003088844822801808404402421418224202211240e0 0x28044102081090050030 [0x3090028044000f, 0x3080e0011, 0x500884221012, 0xc08180242014, 0x482840124018, 0x81050604822, 0x90a00141420, 0x28044102],
  decodeTemplate false 0xc08a006009005043028844822801808404402481418224202211280e0 0x88024042081090050030 [0x30a0018044000f, 0xc083020e0011, 0x884248420012, 0x482840128014, 0x280141822018, 0x88050504221, 0x24042090600900, 0x81],
  decodeTemplate false 0xc08a006009005043028844822801888404402481418224202211200e0 0x28024042081090050030 [0x3090028044000f, 0xc083020e0011, 0x884248120012, 0x600188822014, 0x24a00482141018, 0x50504221, 0x90840420, 0x28042081],
  decodeTemplate false 0xc08a006009005043028844822801888404402441418224202211200e0 0x48024042081090050030 [0x3090028044000f, 0xc083020e0011, 0x188244420012, 0x482840221014, 0x600884141018, 0x81050504822, 0x42090a00120, 0x48024],
  decodeTemplate false 0xc08a006009005043028844822881808404402441418224202211280e0 0x48024042081090050030 [0x3060018084000f, 0xa005040e0011, 0x81244128012, 0x288440822014, 0x24482141018, 0x50302884420, 0x42090c08221, 0x48900],
  decodeTemplate false 0xc08a006049005003028844822801808404402481418224202211280e0 0x88024042401090050030 [0x3090028044000f, 0xc083020e0011, 0x884248420012, 0x482840128014, 0x604141822018, 0x50180221, 0x24042090a00500, 0x88401]
]

private def rows132 : List Template :=
[
  decodeTemplate false 0xc08a006049005003028844822881808404402401418224202211280e0 0x48024042081090050030 [0x30a0018044000f, 0xc083020e0011, 0x288141420012, 0x482840128014, 0x42500884221018, 0x81050604822, 0x24090900240, 0x48],
  decodeTemplate false 0xc08a006049005003028844822801888404402481418224202211240e0 0x28044042081090050030 [0x3050028084000f, 0xc083020e0011, 0x884248420012, 0x188440822014, 0xa00482141018, 0x81050124, 0x44090900221, 0x28042604],
  decodeTemplate false 0xc08a006049005003028844822881808404402401418224202211240e0 0x28044042081090050030 [0x3090024000f, 0xc083020e0011, 0x288440124012, 0x482840221014, 0x884141420018, 0x50604180822, 0x28042090a00500, 0x44081],
  decodeTemplate false 0xc08a006009045023008824842801808404402481418204202211280e0 0x88024022081090050030 [0x3060018084000f, 0xc083000e0011, 0x484248820012, 0x882440128014, 0x280141420018, 0x88050502221, 0x22090904, 0x24081a00],
  decodeTemplate false 0xc08a006009045023008824842801888404402481418204202211200e0 0x28044022081090050030 [0x3028084000f, 0xc083000e0011, 0x484248120012, 0x600188820014, 0x882141420018, 0x28081050a00502, 0x90904440221, 0x44022],
  decodeTemplate false 0xc08a006009045023008824842801888404402441418204202211200e0 0x48024022081090050030 [0x3028084000f, 0x6009040e0011, 0x188244420012, 0x882440221014, 0x484141820018, 0x24081050a00502, 0x90c08120, 0x48022300],
  decodeTemplate false 0xc08a006009045023008824842881808404402441418204202211280e0 0x48024042081090050030 [0x3030044000f, 0x6009040e0011, 0xc08180244012, 0x288141420014, 0x484840221018, 0x50882128, 0x48090502820, 0x24042081a00],
  decodeTemplate false 0xc08a006009045023088824842801808404402441418204202211200e0 0x88024042081090050030 [0x3028084000f, 0x6009040e0011, 0xc08180244012, 0x308882420014, 0x484141820018, 0x88050502221, 0x90a00440120, 0x24042081],
  decodeTemplate false 0xc08a046009005023008824842801808404402481418204202211280e0 0x88044022081090050030 [0x3060018084000f, 0xc083000e0011, 0x900484248012, 0x882440128014, 0x280141820018, 0x88050502221, 0x90a04420, 0x44022081],
  decodeTemplate false 0xc08a046009005023008824842801888404402481418204202211240e0 0x28044022081090050030 [0x3090028044000f, 0xa045020e0011, 0x484248820012, 0x188840221014, 0x882141420018, 0x81050c08124, 0x44022090300, 0x28600],
  decodeTemplate false 0xc08a046009005023008824842801888404402421418204202211240e0 0x28044022081090050030 [0x3090028044000f, 0xa045020e0011, 0x484141820012, 0x188242420014, 0x600882124018, 0x50c08221, 0x22090300840, 0x28044081],
  decodeTemplate false 0xc08a046009005023088824842801808404402421418204202211240e0 0x88044022081090050030 [0x3090028044000f, 0xa045020e0011, 0x484141820012, 0xc08180242014, 0x600882124018, 0x88050221, 0x90308840420, 0x44022081]
]

private def rows144 : List Template :=
[
  decodeTemplate false 0xc00a006009005003008884842821818444482411428224212281240e0 0x108204402801090050030 [0x30c0030000f, 0x6009000e0011, 0xa00181448012, 0x888142421014, 0x484241822018, 0x801050282124, 0x90500844228, 0x108204402],
  decodeTemplate false 0xc00a006009005003088884842821818444482411428224212201240e0 0x28204402801090050030 [0x3060090000f, 0xc003080e0011, 0xa00181448012, 0x888142421014, 0x484241822018, 0x801050282124, 0x90500844220, 0x28204402],
  decodeTemplate false 0xc00a006089005003008884842821818444402411428224212201240e0 0x28204402801090050030 [0x30c0030000f, 0x6089000e0011, 0x28484241012, 0x888142421014, 0x801282440124018, 0x204050181822, 0x90500844220, 0x402a00],
  decodeTemplate false 0xc00a006089085003008804842821818444402411428224212201240e0 0x28204402801090050030 [0x3030088044000f, 0x2044029080e0011, 0x28484241012, 0xa00142421014, 0xc00282124018, 0x50608181822, 0x90500844220, 0x801],
  decodeTemplate false 0xc00a006009005003008884842821818444482411428224212241280e0 0x208104402801090050030 [0x3060090000f, 0xa005000e0011, 0x181448224012, 0x888142421014, 0x484241822018, 0x50c00282128, 0x402090300844, 0x208104801],
  decodeTemplate false 0xc00a006009005003088884842821818444482411428224212241200e0 0x28104402801090050030 [0x30a0050000f, 0xc003080e0011, 0x181448224012, 0x888142421014, 0x484241822018, 0x28050900282, 0x90600844120, 0x104402801],
  decodeTemplate false 0xc00a006009005083008884842821818444402411428224212241200e0 0x28104402801090050030 [0x3060090000f, 0xa005080e0011, 0x181440224012, 0x888142421014, 0x282844120018, 0x50300484822, 0x28104090c00241, 0x402801],
  decodeTemplate false 0xc00a006089005003008884842821818444402411428224212241280e0 0x48104402801090050030 [0x30c0030000f, 0x6089000e0011, 0x484241128012, 0x888142421014, 0x500282844018, 0x50181822, 0x801090440224, 0x48104402a00],
  decodeTemplate false 0xc00a006089085003008804842821818444402411428224212241200e0 0x28104402801090050030 [0x3050088000f, 0x1046080e0011, 0xc00181224012, 0xa00142421014, 0x282844120018, 0x50300484822, 0x402090908241, 0x28801440],
  decodeTemplate false 0xc08a006009005003008804842821818444402411428224212241280e0 0x48104402801090050030 [0x3030088044000f, 0x6009000e0011, 0xc08181224012, 0xa00142421014, 0x500282844018, 0x50484822, 0x402090241128, 0x48104801],
  decodeTemplate false 0xc08a006009005003088804842821818444402411428224212241200e0 0x28104402801090050030 [0x3088044000f, 0x6009000e0011, 0xc08181224012, 0xa00142421014, 0x282844120018, 0x50308484822, 0x28090500241, 0x104402801],
  decodeTemplate false 0xc00a006009005083048884802821818404442411428224212281200e0 0x48804402801090050030 [0x3048084000f, 0x8045080e0011, 0x888241120012, 0xc00142228014, 0x900282421018, 0x50600181822, 0x90a00444, 0x48402801304]
]

private def rows156 : List Template :=
[
  decodeTemplate false 0xc00a006089005003048884802821818404442411428224212201280e0 0x48024402801090050030 [0x30a0048000f, 0xc003040e0011, 0x241128012, 0x888142421014, 0x900282444018, 0x50608181822, 0x90500840220, 0x48024402801],
  decodeTemplate false 0xc00a006009005083048884842821818444402411428224212281200e0 0x48024402801090050030 [0x3090044000f, 0xa005080e0011, 0x484241120012, 0x888142421014, 0x24c00282018, 0x50600181822, 0x402090844228, 0x48801304],
  decodeTemplate false 0xc00a006089005003048884842821818444402411428224212201280e0 0x48024402801090050030 [0x3090044000f, 0xc003040e0011, 0x484241128012, 0x888142220014, 0x282844421018, 0x50608181822, 0x48024090a00500, 0x402801],
  decodeTemplate false 0xc00a006089085003048804842821818444402411428224212201200e0 0x48024402801090050030 [0x3088044000f, 0xc003040e0011, 0x908484241012, 0xa00142421014, 0x282844120018, 0x50608181822, 0x48801090500220, 0x24402],
  decodeTemplate false 0xc08a006009005003048804842821818444402411428224212201280e0 0x48024402801090050030 [0x3090044000f, 0xc083040e0011, 0x484241128012, 0x880142220014, 0x282844421018, 0x50600181822, 0x48024090a00500, 0x402801],
  decodeTemplate false 0xc08a006009005003048804842821818444402411428224212281200e0 0x48024402801090050030 [0x3090044000f, 0xc083040e0011, 0x484241120012, 0x880142228014, 0x282844421018, 0x50600181822, 0x48024090a00500, 0x402801],
  decodeTemplate false 0xc00a006009085043008804802821818444482411428224212281200e0 0x88024402801090050030 [0x3030088000f, 0x6009080e0011, 0x24a00181448012, 0x801480142228014, 0x504241822018, 0x50282421, 0x402090844120, 0x88c00],
  decodeTemplate false 0xc00a006009085043008804882821818444402411428224212281200e0 0x48024402801090050030 [0x3030088044000f, 0x6009080e0011, 0x488241120012, 0xc00142228014, 0x282844421018, 0x50181822, 0x48090a00504, 0x24402801],
  decodeTemplate false 0xc08a006009005043008804802821818444402411428224212281200e0 0x48024402801090050030 [0x3030088044000f, 0xa005040e0011, 0xc08241120012, 0x801480142228014, 0x282844421018, 0x50600181822, 0x48024402090900, 0x0],
  decodeTemplate false 0xc00a006009085043008804802821818444482411428224212241200e0 0x28084402801090050030 [0x30a0048000f, 0x6009080e0011, 0x181448224012, 0x880142421014, 0x282844120018, 0x50504822, 0x28090c00241, 0x84402801300],
  decodeTemplate false 0xc00a006089005043008884802821818444402411428224212241280e0 0x48084402801090050030 [0x3030044000f, 0xa005040e0011, 0x84c00241128012, 0x888142421014, 0x282844018, 0x50608181822, 0x48402090900224, 0x801480],
  decodeTemplate false 0xc00a006089085043008804802821818444402411428224212241200e0 0x28084402801090050030 [0x30a0048000f, 0x4029080e0011, 0xc00181224012, 0x880142421014, 0x282844120018, 0x84050608822, 0x28090504241, 0x801300440]
]

private def rows168 : List Template :=
[
  decodeTemplate false 0xc00a086009005043008804802821818444482411428224212241280e0 0x88084402801090050030 [0x3090048000f, 0xa085040e0011, 0x181448224012, 0x880142421014, 0x84241822018, 0x50c00282128, 0x402090300844, 0x88801600],
  decodeTemplate false 0xc00a086009005043008804882821818444402411428224212241280e0 0x48084402801090050030 [0x3030088044000f, 0xa085040e0011, 0x84c00241128012, 0x801488142014, 0x282844421018, 0x50600181822, 0x48402090900224, 0x0],
  decodeTemplate false 0xc08a006009005043008804802821818444402411428224212241280e0 0x48084402801090050030 [0x3090044000f, 0xa005040e0011, 0xc08181224012, 0x880142421014, 0x282844018, 0x50300480822, 0x402090241128, 0x48084801600],
  decodeTemplate false 0xc08a006009005043088804802821818444402411428224212241200e0 0x28084402801090050030 [0x3060090000f, 0xa005040e0011, 0x181440224012, 0x880142421014, 0x282844120018, 0x50308480822, 0x90c08241, 0x28084402801],
  decodeTemplate false 0xc00a006009085043008844802821818404482411428224212281200e0 0x88024402801090050030 [0x3030048084000f, 0x6009080e0011, 0x24a00181448012, 0xc00142228014, 0x402884241120018, 0x50282421, 0x90504822, 0x88801],
  decodeTemplate false 0xc08a006009005043008844802821818404402411428224212281200e0 0x48024402801090050030 [0x3090044000f, 0xa005040e0011, 0x884241120012, 0x801480142228014, 0x282840421018, 0x50600181822, 0x24090c08300, 0x48402],
  decodeTemplate false 0xc00a006089005043008844802821818484402411428224212241280e0 0x88044402801090050030 [0x3030048000f, 0x6089000e0011, 0x181848224012, 0x88a00142421014, 0x504241822018, 0x50c00282128, 0x44402801090, 0x884440],
  decodeTemplate false 0xc00a006089085043008844802821818404402411428224212241200e0 0x28044402801090050030 [0x3030048084000f, 0xa005040e0011, 0x884241120012, 0x142421014, 0x44c00282018, 0x50608181822, 0x90908440224, 0x28402801],
  decodeTemplate false 0xc00a086009005043008844882821818404402411428224212241280e0 0x48044402801090050030 [0x3030044000f, 0xa085040e0011, 0x884241128012, 0x801488142014, 0x282840421018, 0x50600181822, 0x48090c00224, 0x44402900],
  decodeTemplate false 0xc08a006009005043008844802821818404402411428224212241280e0 0x88044402801090050030 [0x3030048084000f, 0xa005040e0011, 0x884241128012, 0x88142421014, 0x900282440018, 0x50600181822, 0x90c08224, 0x44402801],
  decodeTemplate false 0xc08a006009005043088844802821818404402411428224212241200e0 0x28044402801090050030 [0x3090044000f, 0x4023080e0011, 0x884241120012, 0xa00142421014, 0x504282840018, 0x50600181822, 0x90c08224, 0x28044801480],
  decodeTemplate false 0xc00a086049045083008804802821818404402411428224212201200e0 0x28024402801090050030 [0x3030088044000f, 0x402a080e0011, 0x24508241012, 0x801480142220014, 0x904282421018, 0x50604181822, 0x90840120, 0x28c00]
]

private def rows180 : List Template :=
[
  decodeTemplate false 0xc08a006049045003008804802821818404402411428224212201280e0 0x48024402801090050030 [0x3030088044000f, 0x4029040e0011, 0x480241128012, 0xc08142220014, 0x282840421018, 0x50604181822, 0x48024090a00500, 0x801],
  decodeTemplate false 0xc08a006049045003088804802821818404402411428224212201200e0 0x28024402801090050030 [0x30a0044000f, 0x4023080e0011, 0xc08241120012, 0x801480142220014, 0x904282421018, 0x50604181822, 0x24090500840, 0x28880],
  decodeTemplate false 0xc00a006009005003088804842821818404422411448284212241220e0 0x88204044802041021090050030 [0x3060084000f, 0xc003080e0011, 0x880144421012, 0x41500282828014, 0x484241122018, 0x802050181224, 0x204021090900442, 0x88044a00],
  decodeTemplate false 0xc00a006089085003008804842821818404422411448204212241220e0 0x88104024802041021090050030 [0x3030084000f, 0x1048026080e0011, 0x880144421012, 0x21908282014, 0x484241122018, 0x50c00181224, 0x90442820, 0x88024041a00500],
  decodeTemplate false 0xc00a006009005003088804842821818484422411448244212201220e0 0x28204802801090050030 [0x3060090000f, 0xc003080e0011, 0x880144421012, 0x28a00181442014, 0x802484241018, 0x50500282824, 0x204090848122, 0x801220],
  decodeTemplate false 0xc00a006009005003088884842821818404422411448244212201220e0 0x28204802801090050030 [0x3060084000f, 0xc003080e0011, 0x888144220012, 0x28a00181442014, 0x801484122018, 0x50500282824, 0x204090900421, 0x802241],
  decodeTemplate false 0xc00a006009005083008804842821818484422411448244212281220e0 0x88204802801090050030 [0x30c0030000f, 0x2048025080e0011, 0x88a00144421012, 0x600181848014, 0x880241122018, 0x50282824, 0x90900442228, 0x801484],
  decodeTemplate false 0xc00a006009085003008804842821818404422411448244212281220e0 0x88204802801090050030 [0x3060084000f, 0xc003000e0011, 0x880144228012, 0xa00181442014, 0x801484122018, 0x50500282824, 0x204090908421, 0x88802241],
  decodeTemplate false 0xc00a006089085003008804842821818404422411448244212201220e0 0x28204802801090050030 [0x3030084000f, 0x8026080e0011, 0x880144220012, 0x28a00181442014, 0x801484122018, 0x50500282824, 0x204090908421, 0xc00241],
  decodeTemplate false 0xc00a086009005083008804842821818404422411448244212201220e0 0x28204802801090050030 [0x3060084000f, 0xc003000e0011, 0x880144220012, 0xa08181442014, 0x801484122018, 0x50508282824, 0x204090900421, 0x28802241],
  decodeTemplate false 0xc00a006009085003048804882821818404422411408244212281220e0 0x48084802801090050030 [0x3050088000f, 0x6009080e0011, 0x488241824012, 0xa00181442014, 0x282840421018, 0x84050c00122, 0x801090140228, 0x48802304],
  decodeTemplate false 0xc00a086009005003048804882821818404422411488244212201220e0 0x28404802801090050030 [0x3060084000f, 0xa085000e0011, 0x404880148220012, 0x801488122014, 0x181442824018, 0x50900282421, 0x28090c00241, 0x802304]
]

private def rows192 : List Template :=
[
  decodeTemplate false 0xc00a006009005083048804842821818484422411408244212281220e0 0x88044802801090050030 [0x3060088014000f, 0x8023040e0011, 0x484848012, 0xa00181442014, 0xc00241122018, 0x50508282824, 0x44801090228, 0x88900421],
  decodeTemplate false 0xc00a006009005083048884842821818404422411408244212281220e0 0x48044802801090050030 [0x3060084000f, 0xc003040e0011, 0x508241824012, 0xa00181442014, 0x44900282421018, 0x50888122, 0x801090140228, 0x48802484],
  decodeTemplate false 0xc00a006009085003048804842821818404422411408244212281220e0 0x88044802801090050030 [0x3060088014000f, 0xc003040e0011, 0x88500241824012, 0xa00181442014, 0x282840421018, 0x801050484122, 0x44090908, 0x802228],
  decodeTemplate false 0xc00a006089005003048804842821818484422411408244212201220e0 0x28044802801090050030 [0x3050088000f, 0x8026080e0011, 0x241824012, 0x28a00181442014, 0x44900282421018, 0x801050484122, 0x90304848, 0xc00140220],
  decodeTemplate false 0xc00a006089085003048804842821818404422411408244212201220e0 0x28044802801090050030 [0x3088014000f, 0xc003040e0011, 0x500241824012, 0x28a00181442014, 0x282840421018, 0x801050484122, 0x44090908220, 0x802608],
  decodeTemplate false 0xc00a086009005003048804842821818404422411488244212201220e0 0x28044802801090050030 [0x3050088000f, 0xc003040e0011, 0x241824012, 0xa08181442014, 0x282840421018, 0x801050484122, 0x802090148220, 0x28044600900],
  decodeTemplate false 0xc00a086009005083048804842821818404422411408244212201220e0 0x28044802801090050030 [0x3060088014000f, 0xc003040e0011, 0x508241824012, 0xa08181442014, 0x282840421018, 0x801050484122, 0x44090900220, 0x28802],
  decodeTemplate false 0xc08a006009005003048804842821818404422411488244212281220e0 0x88044802801090050030 [0x30a0050000f, 0xc083040e0011, 0x801484148012, 0x181840228014, 0x880241122018, 0x50900282421, 0x90442824, 0x88044802600],
  decodeTemplate false 0xc00a006009005083048844802821818404422411408284212201220e0 0x48024802801090050030 [0x30a0048014000f, 0xc003040e0011, 0x508884241012, 0x181442828014, 0x282840421018, 0x801050600122, 0x48090900220, 0x24802],
  decodeTemplate false 0xc00a006009085003048844882821818404422411408204212281220e0 0x48024802801090050030 [0x30a0050000f, 0xc003040e0011, 0x24908241012, 0x181442820014, 0x282840421018, 0x801050488122, 0x802090140228, 0x48600884],
  decodeTemplate false 0xc00a006089085003048844802821818404422411408204212201220e0 0x28024802801090050030 [0x30a0048014000f, 0xc003040e0011, 0x28500884241012, 0x181442820014, 0x282840421018, 0x801050608122, 0x90908220, 0x24802],
  decodeTemplate false 0xc08a006009005003048844802821818404422411488204212281220e0 0x88024802801090050030 [0x3048084000f, 0xc083040e0011, 0xa00148421012, 0x802181228014, 0x884241122018, 0x50500282820, 0x24090900442, 0x88801600]
]

private def rows204 : List Template :=
[
  decodeTemplate false 0xc00a086009045003008804882821818404422411488204212241220e0 0x28404802801090050030 [0x3030084000f, 0x404a080e0011, 0x600880148012, 0x801488122014, 0x181442820018, 0x50904282421, 0x28090c00241, 0x802500224],
  decodeTemplate false 0xc00a086009045083008804842821818404422411408204212241220e0 0x28044802801090050030 [0x3060088014000f, 0x8025080e0011, 0x181840224012, 0x300442820014, 0x904282421018, 0x50a08484122, 0x28090c00241, 0x44801],
  decodeTemplate false 0xc00a086049045083008804802821818404422411408204212201220e0 0x48024802801090050030 [0x3030048084000f, 0x8026040e0011, 0x508241820012, 0xa08181442014, 0x904282421018, 0x50880122, 0x90c00140220, 0x48024801],
  decodeTemplate false 0xc00a006009085003048804882821818444422411408224212281200e0 0x48024102801090050030 [0x3060088014000f, 0x9080e0011, 0xc00241120012, 0x181442228014, 0x282844421018, 0x50304488822, 0x48024090a00500, 0x102801],
  decodeTemplate false 0xc00a086009005003048804882821818444422411408224212201280e0 0x48024102801090050030 [0x3060088014000f, 0xa085000e0011, 0xc00241128012, 0x181442220014, 0x282844421018, 0x50304488822, 0x48024090900, 0x102801],
  decodeTemplate false 0xc00a086009005003048804882821818444422411488224212201200e0 0x28024102801090050030 [0x3060090000f, 0xa085000e0011, 0x880148421012, 0x488241822014, 0x24181442018, 0x50c00282120, 0x102090844220, 0x28801304],
  decodeTemplate false 0xc00a006009005083048804842821818484422411408224212281200e0 0x88024102801090050030 [0x3060088014000f, 0xa005080e0011, 0x24181848012, 0x900442228014, 0x484241822018, 0x50c00282120, 0x90304421, 0x88102801],
  decodeTemplate false 0xc00a006089005003048804842821818484422411408224212201280e0 0x88024102801090050030 [0x30c0014000f, 0x1026080e0011, 0x181848220012, 0x880442128014, 0x484241822018, 0x50900282421, 0x801090304, 0x88024a00500],
  decodeTemplate false 0xc00a006009005083048884842821818444422411408224212281200e0 0x48024102801090050030 [0x30a0014000f, 0xc003040e0011, 0x888241120012, 0x181442228014, 0x900282421018, 0x50484822, 0x90508844, 0x48024102801600],
  decodeTemplate false 0xc00a006009085003048804842821818444422411408224212281200e0 0x48024102801090050030 [0x3060088014000f, 0xc003040e0011, 0x908484241012, 0x181442228014, 0x282844421018, 0x50500822, 0x48090a00120, 0x24102801],
  decodeTemplate false 0xc00a006089005003048884842821818444422411408224212201280e0 0x48024102801090050030 [0x30c0014000f, 0x6089000e0011, 0x24500888241012, 0x181442220014, 0x282844421018, 0x50304822, 0x90a00128, 0x48102801484],
  decodeTemplate false 0xc00a006089005003048884842821818444422411488224212201200e0 0x28024102801090050030 [0x30a0050000f, 0x1026080e0011, 0x801484148220012, 0x241822014, 0x282844120018, 0x50304888421, 0x24090900442, 0x28c00181]
]

private def rows216 : List Template :=
[
  decodeTemplate false 0xc00a006089085003048804842821818444422411408224212201200e0 0x28024102801090050030 [0x3050088000f, 0x9080e0011, 0x484241120012, 0x28a00181442014, 0x282844421018, 0x50304822, 0x90c00140220, 0x24102801608],
  decodeTemplate false 0xc00a086009005003048804842821818444422411408224212201280e0 0x48024102801090050030 [0x3060088014000f, 0xc003040e0011, 0x484241128012, 0xa08181442014, 0x282844421018, 0x50500822, 0x48090900220, 0x24102801],
  decodeTemplate false 0xc00a086009005003048804842821818444422411488224212201200e0 0x88024102801090050030 [0x3050088000f, 0x6009000e0011, 0x484241120012, 0xa08181442014, 0x282844421018, 0x88050304822, 0x90c00148220, 0x24102801],
  decodeTemplate false 0xc00a086009005083048804842821818444422411408224212201200e0 0x48024102801090050030 [0x3060088014000f, 0xc003040e0011, 0x484241120012, 0xa08181442014, 0x282844421018, 0x50508822, 0x48090900220, 0x24102801],
  decodeTemplate false 0xc08a006009005003048804842821818444422411408224212201280e0 0x48024102801090050030 [0x3060088014000f, 0xc083040e0011, 0x484241128012, 0xa00181442014, 0x282844421018, 0x50500822, 0x48090900220, 0x24102801],
  decodeTemplate false 0xc08a006009005003048804842821818444422411488224212281200e0 0x88024102801090050030 [0x3060090000f, 0xc083040e0011, 0xa00484148012, 0x88500241822014, 0x282844421018, 0x50181228, 0x801090442120, 0x24102880],
  decodeTemplate false 0xc00a006009005083048844802821818484422411408224212281200e0 0x88024102801090050030 [0x30a0048014000f, 0x6009000e0011, 0x304848421012, 0x181442228014, 0x884241120018, 0x24050c00282, 0x90508822, 0x88102801],
  decodeTemplate false 0xc00a006009085003048844882821818404422411408224212281200e0 0x48024102801090050030 [0x30a0050000f, 0x6009080e0011, 0x884241120012, 0x181442228014, 0x282840421018, 0x50304488822, 0x24090c00140, 0x48102801],
  decodeTemplate false 0xc00a006089005003048844802821818404422411488224212201200e0 0x28024102801090050030 [0x3050084000f, 0xc003040e0011, 0x884241120012, 0x181442220014, 0x900282421018, 0x50608822, 0x24090a00148, 0x28102801480],
  decodeTemplate false 0xc00a006089005003048844802821818484422411408224212201280e0 0x88024102801090050030 [0x30a0048014000f, 0xc003040e0011, 0x181848220012, 0x801442128014, 0x500884241018, 0x50900282421, 0x90608822, 0x88024102],
  decodeTemplate false 0xc00a006089085003048844802821818404422411408224212201200e0 0x28024102801090050030 [0x30a0048014000f, 0x9080e0011, 0x28500884241012, 0x181442220014, 0x282840421018, 0x50304822, 0x801090608120, 0x24102c00],
  decodeTemplate false 0xc00a086009005003048844882821818404422411408224212201280e0 0x48024102801090050030 [0x3060084000f, 0xa085000e0011, 0x884241128012, 0x181442220014, 0x900282421018, 0x50304488822, 0x24090c00140, 0x48102801]
]

private def rows228 : List Template :=
[
  decodeTemplate false 0xc00a086009005003048844882821818404422411488224212201200e0 0x28024102801090050030 [0x3060090000f, 0xa085000e0011, 0x884148421012, 0x488241822014, 0x181442220018, 0x50c00282120, 0x28090304840, 0x24102801],
  decodeTemplate false 0xc00a086009005083048844802821818404422411408224212201200e0 0x28024102801090050030 [0x3060090000f, 0x102a080e0011, 0x884241120012, 0x181442220014, 0x282840421018, 0x50304480822, 0x24801090508, 0x28c00140],
  decodeTemplate false 0xc08a006009005003048844802821818404422411408224212201280e0 0x48024102801090050030 [0x30a0048014000f, 0xc083040e0011, 0x884241128012, 0x181442220014, 0x282840421018, 0x50500822, 0x48024090600900, 0x102801],
  decodeTemplate false 0xc00a006009085043008804882821818444422411408224212281200e0 0x48024102801090050030 [0x3060088014000f, 0x9080e0011, 0xc00241120012, 0x181442228014, 0x282844421018, 0x50300488822, 0x48090a00504, 0x24102801],
  decodeTemplate false 0xc00a006009085043008804882821818444422411408224212241200e0 0x28084102801090050030 [0x3030088000f, 0x6009080e0011, 0x801488140224012, 0x28a00181442014, 0x282844421018, 0x50504822, 0x90c00241120, 0x84102],
  decodeTemplate false 0xc00a006089005043008884802821818444422411408224212241280e0 0x48084102801090050030 [0x3030048000f, 0xa005040e0011, 0x888140224012, 0x801442128014, 0x282844421018, 0x50608181822, 0x90900241, 0x48084102c00],
  decodeTemplate false 0xc00a006089005043008884802821818444422411488224212241200e0 0x28084102801090050030 [0x30c0030000f, 0x6089000e0011, 0x84a00148421012, 0x480241822014, 0x181844018, 0x102050888224, 0x801090442120, 0x28504282],
  decodeTemplate false 0xc00a006089085043008804802821818444422411408224212241200e0 0x28084102801090050030 [0x30a0048014000f, 0x1026080e0011, 0xc00181224012, 0x880442120014, 0x282844421018, 0x50504822, 0x90908241, 0x28084801300],
  decodeTemplate false 0xc00a086009005043008804882821818444422411408224212241280e0 0x48084102801090050030 [0x3060088014000f, 0xa085040e0011, 0x48c00181224012, 0x801442128014, 0x282844421018, 0x50300488822, 0x90900241, 0x84102],
  decodeTemplate false 0xc00a086009005043008804882821818444422411488224212241200e0 0x28084102801090050030 [0x3030088000f, 0xa085040e0011, 0xc00148224012, 0x488241822014, 0x600181844018, 0x50900282421, 0x801090442120, 0x28084102],
  decodeTemplate false 0xc08a006009005043088804802821818444422411408224212241200e0 0x28084102801090050030 [0x30a0048014000f, 0x3080e0011, 0xc08181224012, 0x880442120014, 0x282844421018, 0x50504822, 0x28090900241, 0x84102801600],
  decodeTemplate false 0xc00a006009085043008844882821818404422411408224212281200e0 0x48024102801090050030 [0x30c0014000f, 0x6009080e0011, 0x884241120012, 0x181442228014, 0x282840421018, 0x50300488822, 0x48090a00504, 0x24102801]
]

private def rows240 : List Template :=
[
  decodeTemplate false 0xc00a006009085043008844882821818404422411408224212241200e0 0x28044102801090050030 [0x30c0014000f, 0xa005040e0011, 0x884241120012, 0x28181442014, 0x282840421018, 0x50300488822, 0x90908224, 0x44102801600],
  decodeTemplate false 0xc00a006089005043008844802821818404422411488224212241200e0 0x28044102801090050030 [0x3030048084000f, 0xa005040e0011, 0x884241120012, 0x28181442014, 0x44900282421018, 0x50608822, 0x90c00148224, 0x102801],
  decodeTemplate false 0xc00a006089005043008844802821818484422411408224212241280e0 0x88044102801090050030 [0x30a0048014000f, 0xc003000e0011, 0x181848224012, 0x801442128014, 0x102884241018, 0x50900282421, 0x44090608822, 0x88504],
  decodeTemplate false 0xc00a006089085043008844802821818404422411408224212241200e0 0x28044102801090050030 [0x30c0014000f, 0xa005040e0011, 0x884241120012, 0x28181442014, 0x282840421018, 0x50300480822, 0x90908224, 0x44102801608],
  decodeTemplate false 0xc00a086009005043008844882821818404422411408224212241280e0 0x48044102801090050030 [0x3060084000f, 0xa085040e0011, 0x884241128012, 0x181442014, 0x44900282421018, 0x50300488822, 0x90c00140224, 0x48102801],
  decodeTemplate false 0xc08a006009005043088844802821818404422411408224212241200e0 0x28044102801090050030 [0x3060084000f, 0xa005040e0011, 0x884241120012, 0x28181442014, 0x44900282421018, 0x50308480822, 0x90c08140224, 0x102801],
  decodeTemplate false 0xc00a006089045003008804842821818484422411408224212241280e0 0x88044102801090050030 [0x30c0014000f, 0x1026080e0011, 0x181848224012, 0x880442128014, 0x484241822018, 0x50904282421, 0x44801090300, 0x88a00500],
  decodeTemplate false 0xc00a006089045003008884842821818404422411408224212241280e0 0x48044102801090050030 [0x30a0014000f, 0x6089040e0011, 0x48c00181224012, 0x801442128014, 0x282840421018, 0x50300484822, 0x90500241, 0x44102888],
  decodeTemplate false 0xc00a086009045083008804842821818404422411408224212241200e0 0x28044102801090050030 [0x3060088014000f, 0x5080e0011, 0x181840224012, 0xa08442120014, 0x904282421018, 0x50300484822, 0x28102090c00241, 0x44801],
  decodeTemplate false 0xc08a006009045003088804842821818404422411408224212241200e0 0x28044102801090050030 [0x3060088014000f, 0x3080e0011, 0x181840224012, 0xa00442120014, 0x904282421018, 0x50484822, 0x102090c08241, 0x28044801500],
  decodeTemplate false 0xc00a086049005083008804802821818444422411408224212201240e0 0x28084102801090050030 [0x3030088000f, 0x102a080e0011, 0xc00241124012, 0x181442220014, 0x282844421018, 0x84050508822, 0x28801090604140, 0x900480],
  decodeTemplate false 0xc08a006049005003088804802821818444422411408224212201240e0 0x28084102801090050030 [0x3088014000f, 0x6049000e0011, 0xc08241124012, 0x181442220014, 0x282844421018, 0x50308480822, 0x28090a00500, 0x84102801]
]

private def rows252 : List Template :=
[
  decodeTemplate false 0xc00a086049005083008844802821818404422411408224212201240e0 0x28044102801090050030 [0x3030048084000f, 0x102a080e0011, 0x884140421012, 0x900442220014, 0xc00282124018, 0x50604181822, 0x90508241, 0x28044801],
  decodeTemplate false 0xc08a006049005003088844802821818404422411408224212201240e0 0x28044102801090050030 [0x30a0048014000f, 0x6049000e0011, 0x308884421012, 0x181442220014, 0x282840124018, 0x50500822, 0x102090c08241, 0x28044801],
  decodeTemplate false 0xc00a086049045083008804802821818404422411408224212201200e0 0x28024102801090050030 [0x3030048084000f, 0x102a080e0011, 0x880241120012, 0x181442220014, 0x904282421018, 0x50508822, 0x28801090604140, 0x24c00],
  decodeTemplate false 0xc08a006049045003088804802821818404422411408224212201200e0 0x28024102801090050030 [0x3050088000f, 0x9040e0011, 0xc08241120012, 0x181442220014, 0x282840421018, 0x50308480822, 0x24090a00140, 0x28102801604],
  decodeTemplate false 0xc08a046009005043088804802821818404422411408224212201200e0 0x28024102801090050030 [0x3060084000f, 0x102a040e0011, 0x28504880241012, 0x181442220014, 0x900282421018, 0x50308480822, 0x90c08120, 0x24801140],
  decodeTemplate false 0xc00a086009045003028804882801818404442411408224212241280e0 0x48084042801090050030 [0x3060088014000f, 0xa085000e0011, 0x801280444128012, 0x488241822014, 0x181840224018, 0x50904421, 0x48090c00302, 0x84042],
  decodeTemplate false 0xc00a086009045003028804882801818404442411488224212241200e0 0x28084042801090050030 [0x3050028084000f, 0x6009040e0011, 0x880148224012, 0x488241120014, 0x181444822018, 0x84050a08421, 0x28090c00302, 0x42801],
  decodeTemplate false 0xc00a086009045003028804882841818404442411488224212201200e0 0x28024042801090050030 [0x3060084000f, 0xa085000e0011, 0x284148421012, 0x880241120014, 0x181444822018, 0x50904488220, 0x24090c00302, 0x28042801],
  decodeTemplate false 0xc00a086009045003028804842801818404482411408224212241280e0 0x88044042801090050030 [0x3050028084000f, 0x6009040e0011, 0x181448224012, 0x880241128014, 0x484140822018, 0x50a08421, 0x44090c00302, 0x88042801],
  decodeTemplate false 0xc00a006089005043028884802841818404422411408244212201280e0 0x48044022801090050030 [0x30a0048014000f, 0x6089000e0011, 0x284840128012, 0x22888241014, 0x181442824018, 0x50302421, 0x48801090504220, 0x44c00],
  decodeTemplate false 0xc00a006089005043028884802841818404422411488244212201200e0 0x28044022801090050030 [0x3048084000f, 0x6089000e0011, 0x284148421012, 0x888241120014, 0x181442824018, 0x801050504220, 0x28044090c00302, 0x22a00],
  decodeTemplate false 0xc00a006089005043028844802801818404422411488284212241200e0 0x88044022801090050030 [0x3090028000f, 0xa005040e0011, 0x884148421012, 0x480241828014, 0x181442224018, 0x801050608120, 0x90302840, 0x88044022c00]
]

private def rows264 : List Template :=
[
  decodeTemplate false 0xc00a006009085043028804802881818444422411408224212241200e0 0x28084082801090050030 [0x3060088014000f, 0xc003020e0011, 0x288844421012, 0x28a00181442014, 0x84241822018, 0x50908480224, 0x801090120, 0x82504],
  decodeTemplate false 0xc00a006089005043028884802801818444422411408224212241280e0 0x48084082801090050030 [0x30c0028014000f, 0x6089000e0011, 0x480844128012, 0xa00181442014, 0x84241822018, 0x50888224, 0x48090302421, 0x82801504],
  decodeTemplate false 0xc00a006089085043028804802801818444422411408224212241200e0 0x28084082801090050030 [0x3088014000f, 0xc003020e0011, 0x280844421012, 0x28a00181442014, 0x84241822018, 0x50908480224, 0x801090608120, 0x82504],
  decodeTemplate false 0xc00a086009005043028804882801818444422411408224212241280e0 0x48084082801090050030 [0x30c0028014000f, 0xa085040e0011, 0x900488241012, 0x880442128014, 0x600181822018, 0x84050302421, 0x48801090224, 0x82844],
  decodeTemplate false 0xc00a086009005043028804882801818444422411488224212241200e0 0x28084082801090050030 [0x3090028000f, 0xc003020e0011, 0x84148421012, 0x488241822014, 0x600181844018, 0x50880224, 0x90a08442120, 0x28082801504],
  decodeTemplate false 0xc00a006009085043028804882841818444422411408224212281200e0 0x48024082801090050030 [0x3060088014000f, 0xa005040e0011, 0x488241120012, 0x801442228014, 0x284822018, 0x82050908421, 0x90302844, 0x48024c00181],
  decodeTemplate false 0xc00a006089005043028884802841818444422411408224212201280e0 0x48024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x608181844012, 0x888442220014, 0x504241822018, 0x801050284128, 0x48090900421, 0x24082],
  decodeTemplate false 0xc00a006089085043028804802841818444422411408224212201200e0 0x48024082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x608181844012, 0x880442120014, 0x504241822018, 0x50908284421, 0x48801090220, 0x24082],
  decodeTemplate false 0xc00a086009005043028804882841818444422411408224212201280e0 0x48024082801090050030 [0x30c0014000f, 0xa085040e0011, 0x24900488241012, 0x181442220014, 0x284822018, 0x50302880421, 0x90600844128, 0x48082801],
  decodeTemplate false 0xc00a086009005043028804882841818444422411488224212201200e0 0x28024082801090050030 [0x3060090000f, 0xc003020e0011, 0x284148421012, 0x488241822014, 0x181844220018, 0x28050504880, 0x90a08442120, 0x24082801],
  decodeTemplate false 0xc08a006009005043028804802841818444422411408224212201280e0 0x48024082801090050030 [0x30a0048014000f, 0xc083020e0011, 0x181844220012, 0x880442128014, 0x504241822018, 0x50900284421, 0x48024801090600, 0x82],
  decodeTemplate false 0xc08a006009005043028804802841818444422411488224212281200e0 0x88024082801090050030 [0x3090048000f, 0xc083020e0011, 0x284148421012, 0x88241822014, 0x600181844018, 0x50504880228, 0x90a00442120, 0x24082801]
]

private def rows276 : List Template :=
[
  decodeTemplate false 0xc00a006009085043028844882801818404422411408224212281200e0 0x48024082801090050030 [0x30c0028014000f, 0x6009080e0011, 0x488241120012, 0x801442228014, 0x302884421018, 0x50181822, 0x90504840, 0x48024082a00],
  decodeTemplate false 0xc08a006009005043028844802801818404422411488224212281200e0 0x88024082801090050030 [0x3028084000f, 0xc083020e0011, 0x884148421012, 0x181442228014, 0x480241822018, 0x82050a00120, 0x24090600900, 0x88801504],
  decodeTemplate false 0xc00a006009085043028844802881818404422411408224212241200e0 0x28044082801090050030 [0x3048084000f, 0xc003020e0011, 0x884140421012, 0x801288442120014, 0x504241822018, 0x50181224, 0x44090600908, 0x28082a00],
  decodeTemplate false 0xc00a006009085043028844882801818404422411408224212241200e0 0x28044082801090050030 [0x30c0028014000f, 0x6009080e0011, 0x488840224012, 0x28a00181442014, 0x302884421018, 0x50504822, 0x90241120, 0x44082801],
  decodeTemplate false 0xc00a006089005043028844802801818484422411408224212241280e0 0x88044082801090050030 [0x30a0048014000f, 0xc003020e0011, 0x181848224012, 0x801280442128014, 0x884241018, 0x88050504822, 0x44090900421, 0x82608],
  decodeTemplate false 0xc00a006089085043028844802801818404422411408224212241200e0 0x28044082801090050030 [0x30c0028014000f, 0x3020e0011, 0x884421012, 0x28a00181442014, 0x504241822018, 0x50908480224, 0x90608840120, 0x44082801],
  decodeTemplate false 0xc00a086009005043028844882801818404422411408224212241280e0 0x48044082801090050030 [0x30c0028014000f, 0xa085040e0011, 0x488840224012, 0x801442128014, 0x884241018, 0x50600181822, 0x44090302421, 0x48082900],
  decodeTemplate false 0xc00a086009005043028844882801818404422411488224212241200e0 0x28044082801090050030 [0x3028084000f, 0xc003020e0011, 0x884148421012, 0x488241822014, 0x181442224018, 0x82050a08120, 0x28801090504, 0x44600900],
  decodeTemplate false 0xc08a006009005043028844802881818404422411408224212241280e0 0x48044082801090050030 [0x30a0048014000f, 0x5040e0011, 0x884241128012, 0x900288442014, 0x44600181822018, 0x82050c08224, 0x90302840421, 0x48801],
  decodeTemplate false 0xc08a006009005043028844802881818404422411488224212241200e0 0x28044082801090050030 [0x30a0048000f, 0xc083020e0011, 0x884148421012, 0x900288442014, 0x504241822018, 0x50181224, 0x90600840120, 0x28044082801],
  decodeTemplate false 0xc00a086009045003028804882801818404422411408224212241280e0 0x48044082801090050030 [0x30c0028014000f, 0x3020e0011, 0x904488241012, 0x880442128014, 0x44600181822018, 0x82050a08421, 0x90500840224, 0x48801],
  decodeTemplate false 0xc00a086009045003028804882801818404422411488224212241200e0 0x28044082801090050030 [0x3050028084000f, 0xc003020e0011, 0x880148421012, 0x488241822014, 0x181442224018, 0x82050a08120, 0x28090600904, 0x44801]
]

private def rows288 : List Template :=
[
  decodeTemplate false 0xc00a006089045003028804802841818484422411408224212201280e0 0x88024082801090050030 [0x3088014000f, 0xc003020e0011, 0x284848421012, 0x181442220014, 0x480241822018, 0x82050a00128, 0x90608904, 0x88024801500],
  decodeTemplate false 0xc00a006089045003028884802841818404422411488224212201200e0 0x28024082801090050030 [0x3048084000f, 0xc003020e0011, 0x284148421012, 0x888241120014, 0x24a00181442018, 0x50608822, 0x90904220, 0x28082801500],
  decodeTemplate false 0xc00a086009045003028804882841818404422411408224212201280e0 0x48044082801090050030 [0x3050084000f, 0xc003020e0011, 0x904488241012, 0xa08181442014, 0x284140421018, 0x50600880128, 0x44090822, 0x48082801220],
  decodeTemplate false 0xc00a086009045003028804882841818404422411488224212201200e0 0x28044082801090050030 [0x3050084000f, 0xa080e0011, 0xc00284148012, 0x488241822014, 0x181442220018, 0x50302880421, 0x28090600904, 0x44082801120],
  decodeTemplate false 0xc00a086009045083028804802841818404422411408224212201200e0 0x28044082801090050030 [0x3060088014000f, 0xc003020e0011, 0x284840421012, 0xa08181442014, 0x480241822018, 0x82801050120, 0x44090508220, 0x28904],
  decodeTemplate false 0xc08a006009045003028804802841818404422411408224212201280e0 0x48024082801090050030 [0x30a0048014000f, 0xc083020e0011, 0x284840421012, 0x181442220014, 0x500241822018, 0x50600880128, 0x48090904, 0x24082801],
  decodeTemplate false 0xc08a006009045003028804802841818404422411488224212281200e0 0x88024082801090050030 [0x3048084000f, 0xc083020e0011, 0x801284148012, 0x181442228014, 0x880241120018, 0x88050600822, 0x90904421, 0x24082a00500],
  decodeTemplate false 0xc08a006009045003028804842801818404422411488224212281200e0 0x88024082801090050030 [0x3050028084000f, 0xc083020e0011, 0x880148421012, 0x181442228014, 0x484241822018, 0x82050a00120, 0x90600904, 0x88024801],
  decodeTemplate false 0xc00a006089045003028804842801818484422411408224212241280e0 0x88044082801090050030 [0x30c0028014000f, 0x6089040e0011, 0x181848224012, 0x880442128014, 0x484241822018, 0x88050302421, 0x44090a00500, 0x82801],
  decodeTemplate false 0xc00a006089045003028884842801818404422411488224212241200e0 0x28044082801090050030 [0x3050028084000f, 0xc003020e0011, 0xa00148421012, 0x888241120014, 0x181442224018, 0x50484822, 0x90608904, 0x28044082801],
  decodeTemplate false 0xc00a086009045003028804842801818404422411408224212241280e0 0x48044082801090050030 [0x30c0028014000f, 0xa085000e0011, 0x181840224012, 0x880442128014, 0x484241822018, 0x50302421, 0x48090600904, 0x44082801],
  decodeTemplate false 0xc00a086009045003028804842801818404422411488224212241200e0 0x28044082801090050030 [0x3050028084000f, 0xc003020e0011, 0x880148224012, 0xa08181442014, 0x484241822018, 0x82050904421, 0x44801090600120, 0x28]
]

private def rows300 : List Template :=
[
  decodeTemplate false 0xc00a086009045083028804842801818404422411408224212241200e0 0x28044082801090050030 [0x30c0028014000f, 0x5080e0011, 0x181840224012, 0xa08442120014, 0x484241822018, 0x50302880421, 0x28090600904, 0x44082801],
  decodeTemplate false 0xc08a006009045003028804842881818404422411408224212241280e0 0x48044082801090050030 [0x3060088014000f, 0xc083020e0011, 0x181840224012, 0xa00442128014, 0x484241822018, 0x50904288421, 0x44801090500, 0x48082],
  decodeTemplate false 0xc08a006009045003028804842881818404422411488224212241200e0 0x28044082801090050030 [0x3050084000f, 0xc083020e0011, 0x880148421012, 0x801288442120014, 0x484241822018, 0x50181224, 0x28090600904, 0x44082a00],
  decodeTemplate false 0xc00a086049005003028804882801818444422411408224212201280e0 0x48024082801090050030 [0x30c0028014000f, 0x3020e0011, 0x24900488241012, 0x880442128014, 0x604181822018, 0x82050a08421, 0x90500844220, 0x48801],
  decodeTemplate false 0xc08a006049005003028804802881818444422411408224212201280e0 0x48024082801090050030 [0x30a0048014000f, 0xc083020e0011, 0x288844421012, 0x181442220014, 0x500241822018, 0x50604880128, 0x48024090900, 0x82801],
  decodeTemplate false 0xc00a086049005003028804882801818444422411488224212201240e0 0x28084082801090050030 [0x3050088000f, 0xc003020e0011, 0x84148421012, 0x488241822014, 0x181844220018, 0x801050280124, 0x90a08442, 0x28082604900],
  decodeTemplate false 0xc00a086049005083028804802801818444422411408224212201240e0 0x28084082801090050030 [0x3048014000f, 0xc003020e0011, 0x280844421012, 0xa08181442014, 0x84241822018, 0x50880124, 0x28090604900, 0x82801508220],
  decodeTemplate false 0xc08a006049005003028804802801818444422411488224212281240e0 0x88084082801110050030 [0x3090048000f, 0x280148822011, 0x880241124012, 0xc083020e0014, 0x82844421018, 0x84801050500228, 0x88110a00442, 0x604181],
  decodeTemplate false 0xc08a006049005003028804802881818444422411488224212201240e0 0x28084082801090050030 [0x3050088000f, 0xc083020e0011, 0x84a00148421012, 0x480241822014, 0x181844220018, 0x801050288124, 0x28090900442, 0x82604],
  decodeTemplate false 0xc00a086049005003028844882801818404422411448224212201280e0 0x48024082801090050030 [0x3050028084000f, 0x6049000e0011, 0x801488144220012, 0xa08181442014, 0x302884421018, 0x82050c00128, 0x90241822, 0x48024],
  decodeTemplate false 0xc00a086049005083028844802801818404422411448224212201200e0 0x48024082801090050030 [0x3090048000f, 0xc003020e0011, 0x280144421012, 0xa08181442014, 0x884241120018, 0x50604822, 0x90508840220, 0x48024082801],
  decodeTemplate false 0xc00a086049045003028804882801818404422411408224212201280e0 0x48024082801090050030 [0x30c0028014000f, 0x3020e0011, 0x904488241012, 0x880442128014, 0x604181822018, 0x82050a08421, 0x90500840220, 0x48024801]
]

private def rows312 : List Template :=
[
  decodeTemplate false 0xc00a086049045003028804882801818404422411488224212201200e0 0x28084082801090050030 [0x3050028084000f, 0xc003020e0011, 0x880148421012, 0x488241822014, 0x181442220018, 0x84050a08120, 0x28090904, 0x82801604],
  decodeTemplate false 0xc00a086049045083028804802801818404422411408224212201200e0 0x48024082801090050030 [0x30c0028014000f, 0x3020e0011, 0x48904421012, 0xa08181442014, 0x480241822018, 0x50604880120, 0x90508840220, 0x24082801],
  decodeTemplate false 0xc08a006049045003028804802801818404422411488224212281200e0 0x88024082801090050030 [0x3050028084000f, 0xc083020e0011, 0x880148421012, 0x181442228014, 0x480241822018, 0x82801050604120, 0x90904, 0x88024a00],
  decodeTemplate false 0xc08a006049045003028804802881818404422411408224212201280e0 0x48024082801090050030 [0x30a0048014000f, 0xc083020e0011, 0x904288421012, 0x181442220014, 0x500241822018, 0x50604880128, 0x24090840, 0x48082801],
  decodeTemplate false 0xc08a006049045003028804802881818404422411488224212201200e0 0x28044082801090050030 [0x3048084000f, 0xc083020e0011, 0x880148421012, 0x801288442120014, 0x82904241018, 0x50604181822, 0x44090500220, 0x28a00],
  decodeTemplate false 0xc08a046009005003028804842801818404422411488224212281240e0 0x88044082801090050030 [0x3050028084000f, 0xc083020e0011, 0x801484148012, 0x181442228014, 0x880241124018, 0x88050600822, 0x90a04421, 0x44082900],
  decodeTemplate false 0xc08a046009005003028804842881818404422411488224212201240e0 0x28044082801090050030 [0x3050084000f, 0xc083020e0011, 0x801484148220012, 0x900288421014, 0x880241124018, 0x50600181822, 0x28090a04442, 0x44082],
  decodeTemplate false 0xc08a046009005003028804842801818404422411448224212281200e0 0x48024082801090050030 [0x3050028084000f, 0xc083020e0011, 0x880144421012, 0x181442228014, 0x484241822018, 0x82050a04120, 0x48024090600900, 0x801],
  decodeTemplate false 0xc08a046009005003028804842881818404422411448224212201280e0 0x48024082801090050030 [0x3050084000f, 0xc083020e0011, 0x801288144012, 0x181442220014, 0x484241822018, 0x82050a04128, 0x48090900421, 0x24600880],
  decodeTemplate false 0xc08a046009005043028804802801818404422411488224212281200e0 0x88024082801090050030 [0x3028084000f, 0xc083020e0011, 0x880148421012, 0x181442228014, 0x480241822018, 0x82050a04120, 0x24090600900, 0x88801504],
  decodeTemplate false 0xc08a046009005043028804802881818404422411408224212201280e0 0x48024082801090050030 [0x3060088014000f, 0xc083020e0011, 0x288840421012, 0x181442220014, 0x504241822018, 0x50a04480128, 0x48024090900, 0x82801],
  decodeTemplate false 0xc08a046009005043028804802881818404422411488224212201200e0 0x28044082801090050030 [0x3048084000f, 0xc083020e0011, 0xa04148421012, 0x801288442120014, 0x504880241018, 0x50181220, 0x44090600822, 0x28082900]
]

private def rows324 : List Template :=
[
  decodeTemplate false 0xc00a006009085043028804882841818424402411408244212281200e0 0x48044022801090050030 [0x30a0014000f, 0xc003020e0011, 0x48284421012, 0x488842120014, 0x181440824018, 0x50504880228, 0x22090908241, 0x44801600],
  decodeTemplate false 0xc00a086009005043028804882841818424402411408244212201280e0 0x48044022801090050030 [0x3060088014000f, 0xa085040e0011, 0x801284440128012, 0x22900488241014, 0x181842220018, 0x50302824, 0x44090421, 0x48c00],
  decodeTemplate false 0xc00a086009005043028804882841818424402411488244212201200e0 0x28044022801090050030 [0x3088044000f, 0xa085040e0011, 0x284148421012, 0x22900488241014, 0x181842220018, 0x50302824, 0x44090c00120, 0x28801600],
  decodeTemplate false 0xc00a006009085043028844882801818424402411408204212281200e0 0x48024022801090050030 [0x3028044000f, 0x6009080e0011, 0x488241820012, 0x181842228014, 0x884140421018, 0x24050c00302, 0x48022090a00504, 0x801120],
  decodeTemplate false 0xc00a006009085043028844882801818424402411408204212241200e0 0x28044022801090050030 [0x3028044000f, 0xa005040e0011, 0x884140421012, 0x488241820014, 0x181842224018, 0x28050c00302, 0x44022090600908, 0x801120],
  decodeTemplate false 0xc00a086009005043028844882801818424402411408204212241280e0 0x48044022801090050030 [0x3090028044000f, 0xa085040e0011, 0x801488140224012, 0x600181842014, 0x22884241018, 0x50c00128, 0x44090302421, 0x48820],
  decodeTemplate false 0xc00a086009005043028844882801818424402411488204212241200e0 0x28044022801090050030 [0x3090028044000f, 0xa085040e0011, 0x884148421012, 0x488241120014, 0x181842224018, 0x28050c00302, 0x44090600820, 0x22801],
  decodeTemplate false 0xc00a086009045003028804882801818424442411408204212241280e0 0x48084022801090050030 [0x3060088014000f, 0xa085000e0011, 0x801280444128012, 0x488241820014, 0x181842224018, 0x50904421, 0x48090c00302, 0x84022],
  decodeTemplate false 0xc00a086009045003028804882801818424442411488204212241200e0 0x28084022801090050030 [0x30c0028000f, 0x6009040e0011, 0x880148224012, 0x488241120014, 0x181444820018, 0x84022050a08500, 0x90842421, 0x28801302],
  decodeTemplate false 0xc00a086009045003028804882841818424442411408204212201280e0 0x48024082801090050030 [0x3060088014000f, 0x9040e0011, 0xa08181444012, 0x488241820014, 0x284842421018, 0x82050c00128, 0x48024801090302, 0x500220],
  decodeTemplate false 0xc00a086009045003028804882841818424442411488204212201200e0 0x28024082801090050030 [0x3060088000f, 0xa085000e0011, 0x284148421012, 0x82c00241120014, 0x181444820018, 0x50904488220, 0x24090842, 0x28801302],
  decodeTemplate false 0xc08a006009045003028804842801818424402411488204212281200e0 0x88024022801090050030 [0x3088044000f, 0xc083020e0011, 0xa00148421012, 0x181842228014, 0x484241120018, 0x88022050600904, 0x90500820, 0x24801280]
]

private def rows336 : List Template :=
[
  decodeTemplate false 0xc00a006089045003028804842801818424402411488284212241200e0 0x88044022801090050030 [0x3028044000f, 0x6089040e0011, 0xa00484148012, 0x500241828014, 0x181842224018, 0x50302880421, 0x44090c00120, 0x88022801],
  decodeTemplate false 0xc00a086009045003028804842801818424402411488204212241200e0 0x28044022801090050030 [0x3028044000f, 0x6009040e0011, 0x484241820012, 0x880148421014, 0x181842224018, 0x28050c00302, 0x44022090a08500, 0x801120],
  decodeTemplate false 0xc00a086009045003028804842801818424482411408204212241280e0 0x88044022801090050030 [0x3060088014000f, 0xa085000e0011, 0x181448224012, 0x280842128014, 0x484241820018, 0x88050904421, 0x44090c00302, 0x22801],
  decodeTemplate false 0xc00a086009045083028804842801818424402411408204212241200e0 0x28044022801090050030 [0x30c0028014000f, 0x6009040e0011, 0x484241120012, 0x302880421014, 0x181842224018, 0x50508820, 0x22090a08440, 0x28044801],
  decodeTemplate false 0xc08a006009045003028804842881818424402411408204212241280e0 0x48044022801090050030 [0x3060088014000f, 0xa005000e0011, 0x44288421012, 0x842128014, 0x484241820018, 0x50c08181224, 0x801090302440, 0x48022904],
  decodeTemplate false 0xc08a006009045003028804842881818424402411488204212241200e0 0x28044022801090050030 [0x3050088000f, 0xc083020e0011, 0x484148820012, 0x288842421014, 0x22904241018, 0x50181224, 0x90a00440120, 0x28044801600],
  decodeTemplate false 0xc00a086049005003028804882801818424402411448244212201280e0 0x48084082801090050030 [0x3050028000f, 0x6049000e0011, 0x801488144220012, 0x880241128014, 0x181440824018, 0x82050a08421, 0x90842, 0x48084c00302],
  decodeTemplate false 0xc00a086049045003028804882801818424402411408204212201280e0 0x48044022801090050030 [0x3088014000f, 0x6040e0011, 0x904488241012, 0x280842128014, 0x44c00181220018, 0x50a08421, 0x90302440820, 0x48022801500],
  decodeTemplate false 0xc00a086049045003028804882801818424402411488204212201200e0 0x28044082801090050030 [0x3028044000f, 0xa085000e0011, 0x880148421012, 0x488241820014, 0x604181842018, 0x28050c00302, 0x90904220, 0x44082801120],
  decodeTemplate false 0xc08a046009005003028804842801818424402411488204212281240e0 0x88044022801090050030 [0x3050028000f, 0xc083020e0011, 0x484148820012, 0x181842228014, 0x880241124018, 0x88050a04421, 0x44022090600900, 0x801440],
  decodeTemplate false 0xc08a046009005003028804842881818424402411488204212201240e0 0x28044022801090050030 [0x3090044000f, 0xc083020e0011, 0x801484148220012, 0x288842421014, 0x880241124018, 0x22050a04181, 0x44090500820, 0x28600],
  decodeTemplate false 0xc08a046009005003028804842801818424402411448204212281200e0 0x48024022801090050030 [0x3090028044000f, 0xa045000e0011, 0x880144421012, 0x181842228014, 0x484241120018, 0x24050c08302, 0x48090600820, 0x22801]
]

private def rows348 : List Template :=
[
  decodeTemplate false 0xc08a046009005003028804842881818424402411448204212201280e0 0x48024022801090050030 [0x3050088000f, 0xc083020e0011, 0x288144421012, 0x181842220014, 0x484241820018, 0x50a04128, 0x22090900440, 0x48024801600],
  decodeTemplate false 0xc00a006009085043028804822841818424482411408244212281200e0 0x88044022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181448824012, 0x842228014, 0x482241120018, 0x50908284421, 0x22090a00504, 0x88044801],
  decodeTemplate false 0xc00a006089085043028804822841818424402411408244212201200e0 0x48044022801090050030 [0x3088044000f, 0xc003020e0011, 0x284140421012, 0x608181842014, 0x482241824018, 0x50a00120, 0x48801090504220, 0x44022908],
  decodeTemplate false 0xc00a086009005043028804822841818424402411488244212201200e0 0x28044022801090050030 [0x3088044000f, 0xc003020e0011, 0x284148421012, 0x28600181842014, 0x482241824018, 0x50a08120, 0x801090504220, 0x44022900],
  decodeTemplate false 0xc00a086009005043028804822841818424482411408244212201280e0 0x88044022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181448824012, 0x482241128014, 0x284842421018, 0x88050900220, 0x22090a08504, 0x44801],
  decodeTemplate false 0xc00a006009085043028844822881818424482411408204212241200e0 0x28044022801090050030 [0x30c0014000f, 0xa005040e0011, 0x181448224012, 0x288842120014, 0x482241820018, 0x50302884421, 0x44022090600908, 0x28801],
  decodeTemplate false 0xc00a006089005043028844822801818424402411488284212241200e0 0x88044022801090050030 [0x3090028044000f, 0xc003020e0011, 0x884148421012, 0x482241828014, 0x181842224018, 0x801050608120, 0x22090a00504, 0x88044],
  decodeTemplate false 0xc00a006089085043028844822801818424402411408204212241200e0 0x88044022801090050030 [0x30c0028014000f, 0xa005040e0011, 0x884241120012, 0x608181842014, 0x801482224018, 0x50908421, 0x90302440820, 0x88044022],
  decodeTemplate false 0xc00a086009005043028844822801818424402411488204212241200e0 0x28044022801090050030 [0x3090028044000f, 0xc003020e0011, 0x884148421012, 0x28600181842014, 0x482241120018, 0x801050224, 0x22090a08504, 0x44820],
  decodeTemplate false 0xc00a086009005043028844822801818424482411408204212241280e0 0x88044022801090050030 [0x3060090000f, 0xa085040e0011, 0x181448820012, 0x482241128014, 0x280842421018, 0x50302884, 0x90c00140224, 0x88044022801],
  decodeTemplate false 0xc08a006009005043028844822881818424402411408204212241280e0 0x48044022801090050030 [0x30a0044000f, 0xc083020e0011, 0x884241128012, 0x600181842014, 0x801482140224018, 0x50900288421, 0x48090504820, 0x44022],
  decodeTemplate false 0xc08a006009005043028844822881818424402411488204212241200e0 0x28044022801090050030 [0x30a0044000f, 0xc083020e0011, 0x884148421012, 0x288842120014, 0x482241820018, 0x50181224, 0x22801090504, 0x28044600900]
]

private def rows360 : List Template :=
[
  decodeTemplate false 0xc00a086009045003028804822801818424482411408204212241280e0 0x88084022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181448820012, 0x482241128014, 0x280842421018, 0x84022050a08500, 0x90904, 0x88801224],
  decodeTemplate false 0xc00a086009045003028804822801818424442411408204212241280e0 0x48084022801090050030 [0x30c0028014000f, 0x6009040e0011, 0x181444820012, 0x482241128014, 0x500842224018, 0x50302880421, 0x22090a08, 0x48084801],
  decodeTemplate false 0xc00a086009045003028804822801818424442411488204212241200e0 0x408084022801090050030 [0x3050088000f, 0xc003020e0011, 0xa08444120012, 0x280148820014, 0x904482241018, 0x408050181224, 0x90842421, 0x84022801600],
  decodeTemplate false 0xc00a086009045083028804822801818424442411408204212241200e0 0x48084022801090050030 [0x30c0028014000f, 0x5080e0011, 0xa08181444012, 0x482241820014, 0x842224018, 0x50302880421, 0x48022090600904, 0x84801120],
  decodeTemplate false 0xc08a006009045003028804822881818424442411408204212241280e0 0x48084022801090050030 [0x3060088014000f, 0xc083020e0011, 0x181444820012, 0x482241128014, 0x500842224018, 0x50904288421, 0x48022090a00, 0x84801],
  decodeTemplate false 0xc08a006009045003028804822881818424442411488204212241200e0 0x28084022801090050030 [0x30a0050000f, 0xc083020e0011, 0x880148224012, 0x482241120014, 0x181444820018, 0x50904288421, 0x28090600842, 0x84022801],
  decodeTemplate false 0xc00a086009045003028804822841818424482411408204212201280e0 0x88024022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181448820012, 0x482241128014, 0x284842421018, 0x22050a08500, 0x90904220, 0x88024801],
  decodeTemplate false 0xc00a086009045003028804822841818424442411408204212201280e0 0x48024022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181444820012, 0x482241128014, 0x284842421018, 0x50904220, 0x22090a08500, 0x48024801],
  decodeTemplate false 0xc00a086009045003028804822841818424442411488204212201200e0 0x88024022801090050030 [0x3060088000f, 0xc003020e0011, 0x181444820012, 0x482241120014, 0x284842421018, 0x88050904220, 0x22801090148, 0x24a08500],
  decodeTemplate false 0xc00a086009045083028804822841818424442411408204212201200e0 0x88024022801090050030 [0x3060088014000f, 0xc003020e0011, 0x181444820012, 0x482241120014, 0x284842421018, 0x88050904220, 0x22801090508, 0x24a08],
  decodeTemplate false 0xc08a006009045003028804822841818424442411408204212201280e0 0x48024022801090050030 [0x3060088014000f, 0xc083020e0011, 0x181444820012, 0x482241128014, 0x284842421018, 0x50904220, 0x48022090a00500, 0x24801],
  decodeTemplate false 0xc08a006009045003028804822841818424442411488204212281200e0 0x88024022801090050030 [0x3050088000f, 0xc083020e0011, 0x284148421012, 0x482241820014, 0x22a00181444018, 0x50904228, 0x90600842120, 0x88024801]
]

private def rows372 : List Template :=
[
  decodeTemplate false 0xc00a086049045003028804822801818424402411488204212201200e0 0x88044022801090050030 [0x3028044000f, 0xc003020e0011, 0x880148421012, 0x181842220014, 0x904482241018, 0x88050604820, 0x44090a08120, 0x22801500],
  decodeTemplate false 0xc00a086049045003028804822801818424482411408204212201280e0 0x88084022801090050030 [0x3088014000f, 0xc003020e0011, 0x181448820012, 0x482241128014, 0x280842421018, 0x84022050a08500, 0x90904220, 0x88801604],
  decodeTemplate false 0xc00a086049045083028804822801818424402411408204212201200e0 0x88044022801090050030 [0x30c0028014000f, 0x6040e0011, 0x508241820012, 0x181842220014, 0x904482018, 0x50302880421, 0x90a08440120, 0x88044022801],
  decodeTemplate false 0xc08a006049045003028804822801818424402411488204212281200e0 0x88044022801090050030 [0x3028044000f, 0xc083020e0011, 0xa00148421012, 0x181842228014, 0x904482241018, 0x50604880120, 0x44090500820, 0x88022801],
  decodeTemplate false 0xc08a006049045003028804822881818424402411408204212201280e0 0x48084022801090050030 [0x30a0044000f, 0xc083020e0011, 0x880241128012, 0x181842220014, 0x904482018, 0x50288421, 0x90604140820, 0x48084022801500],
  decodeTemplate false 0xc08a006049045003028804822881818424402411488204212201200e0 0x28044022801090050030 [0x3050088000f, 0xc083020e0011, 0x604148820012, 0x288842421014, 0x482241120018, 0x22050a00181, 0x90904440220, 0x28044801],
  decodeTemplate false 0xc08a046009005003028804822801818424402411448204212281200e0 0x48024022801090050030 [0x3090028044000f, 0xc083020e0011, 0x880241120012, 0x181842228014, 0x482144820018, 0x50a04421, 0x48022801090500, 0x24600],
  decodeTemplate false 0xc08a046009005003028804822881818424402411448204212201280e0 0x48024022801090050030 [0x3060090000f, 0xc083020e0011, 0x880241128012, 0x181842220014, 0x482144820018, 0x50288421, 0x22090a04440, 0x48024801500],
  decodeTemplate false 0xc08a046009005003028804822881818424442411408204212201280e0 0x48024022801090050030 [0x3060088014000f, 0xc083020e0011, 0x181444220012, 0x288842421014, 0x24900482241018, 0x50a04128, 0x48090500820, 0x22801],
  decodeTemplate false 0xc08a046009005003028804822801818424442411488204212281240e0 0x88084022801090050030 [0x3060088000f, 0xc083020e0011, 0x84148421012, 0x181842228014, 0x280444820018, 0x801050482124, 0x22090900241, 0x88a04500],
  decodeTemplate false 0xc08a046009005003028804822881818424442411488204212201240e0 0x28084022801090050030 [0x3060088000f, 0xc083020e0011, 0xa04148421012, 0x28900482241014, 0x181444820018, 0x801050288124, 0x90500842220, 0x84022],
  decodeTemplate false 0xc08a046009005043028804822801818424402411488204212281200e0 0x88024022801090050030 [0x3088044000f, 0xc083020e0011, 0xa04148421012, 0x181842228014, 0x482241120018, 0x50504280820, 0x22090600900, 0x88024801]
]

private def rows384 : List Template :=
[
  decodeTemplate false 0xc08a046009005043028804822881818424402411408204212201280e0 0x48044022801090050030 [0x3088044000f, 0xc083020e0011, 0x241128012, 0x181842220014, 0xa04482140018, 0x50900288421, 0x48090504820, 0x44022801600],
  decodeTemplate false 0xc08a046009005043028804822881818424402411488204212201200e0 0x28044022801090050030 [0x3088044000f, 0xc083020e0011, 0xa04148421012, 0x288842120014, 0x482241820018, 0x22050600181, 0x801090504220, 0x28044900],
  decodeTemplate false 0xc08a046009025003008804842881818404422411488204212221240e0 0x28044082801090050030 [0x3030084000f, 0x6009020e0011, 0x484148820012, 0x288421014, 0x880241124018, 0x50c08181222, 0x28090a04442, 0x44082801500],
  decodeTemplate false 0xc08a046009025003088804842801818404422411408204212221240e0 0x28044082801090050030 [0x3050028084000f, 0xc080e0011, 0x880241124012, 0x181442820014, 0x801484140222018, 0x82050a04421, 0x28044090600902, 0x308],
  decodeTemplate false 0xc08a046009025003008804842881818404422411448204212221280e0 0x48024082801090050030 [0x3030084000f, 0xa045000e0011, 0x288144421012, 0x880442128014, 0x902484241018, 0x50c08181222, 0x48090600820, 0x24082801],
  decodeTemplate false 0xc08a046009025003088804842801818404422411448204212221200e0 0x48024082801090050030 [0x3050028084000f, 0xa040e0011, 0x880144421012, 0x181442820014, 0x902484241018, 0x50c08222, 0x24801090308, 0x48082600120],
  decodeTemplate false 0xc08a046009025043088804802801818404422411408204212221200e0 0x28024082801090050030 [0x3028084000f, 0xc080e0011, 0x480241120012, 0x181442820014, 0x801504222018, 0x50308880421, 0x24090600902, 0x28082a04140],
  decodeTemplate false 0xc08a046009025003008804802821818404442411408204212201280e0 0x48024022801090050030 [0x3030048084000f, 0x6009020e0011, 0x181444820012, 0x880241128014, 0x282140421018, 0x22050a04500, 0x90c08220, 0x48024801],
  decodeTemplate false 0xc08a046009025003008804802821818404442411488204212281240e0 0x88084022801090050030 [0x3030048084000f, 0xa045000e0011, 0x880148421012, 0x181228014, 0x282444820018, 0x88801050600124, 0x22090c08241, 0x84902],
  decodeTemplate false 0xc08a046009025003088804802821818404442411408204212201240e0 0x48084022801090050030 [0x3060084000f, 0xa045000e0011, 0x181444820012, 0x282140421014, 0x880241124018, 0x22801050308480, 0x48090902220, 0x84c08],
  decodeTemplate false 0xc08a046009025003088804842821818404422411448204212201200e0 0x48024022801090050030 [0x3060088000f, 0xa045000e0011, 0xc08144220012, 0x181442820014, 0x484241120018, 0x24801050282, 0x22090308840, 0x48902421],
  decodeTemplate false 0xc08a046009025043008804802821818404422411488204212281200e0 0x88024022801090050030 [0x3030048084000f, 0xa040e0011, 0x880148421012, 0x181442228014, 0x24902241018, 0x50c08282120, 0x90504820, 0x88022801600]
]

private def rows396 : List Template :=
[
  decodeTemplate false 0xc08a046009025043088804802821818404422411408204212201200e0 0x48024022801090050030 [0x3060088014000f, 0x9020e0011, 0x504241820012, 0x181442220014, 0x282840421018, 0x22801050308480, 0x48090a04120, 0x24c08],
  decodeTemplate false 0xc08a046029025043088804802801818404402411408204212201200e0 0x28044022801090050030 [0x3088044000f, 0x3080e0011, 0x504241820012, 0x28602181840014, 0x44902280421018, 0x50a04480120, 0x90c08140220, 0x22801],
  decodeTemplate false 0xc00a006089045023018884802841808424442401408204212221280e0 0x48024082041090050030 [0x30c0018024000f, 0xa005020e0011, 0x444128012, 0x888140222014, 0x284842421018, 0x50301480820, 0x41090608904, 0x48024082],
  decodeTemplate false 0xc00a006089045023018884802841808424442401488204212221200e0 0x28024082041090050030 [0x30a0018000f, 0x6089040e0011, 0x284148421012, 0x28301480842014, 0x444222018, 0x24050502888, 0x90c00240120, 0x82041820],
  decodeTemplate false 0xc00a006089045023018884842801808424402441408204212221280e0 0x48024082041090050030 [0x30a0018044000f, 0x5020e0011, 0x888244421012, 0x280842128014, 0x484140222018, 0x82050301820, 0x41090608904, 0x48024c00],
  decodeTemplate false 0xc00a006089045023018884842801808424402441488204212221200e0 0x28024082041090050030 [0x30a0018044000f, 0x6089040e0011, 0x484148820012, 0x28301842014, 0x82244421018, 0x50888222, 0x24041090502, 0xc00280120],
  decodeTemplate false 0xc08a006049005023018844802801888424402481408204212221240e0 0x28044082041090050030 [0x3090028044000f, 0xa005020e0011, 0x480248124012, 0x188842421014, 0x884140222018, 0x82050c08301, 0x41090604820, 0x28044],
  decodeTemplate false 0xc08a006049005023018844802881808424402401488204212221240e0 0x28044082041090050030 [0x3090048024000f, 0x6040e0011, 0x884148421012, 0x41502288820014, 0x842124018, 0x50c08180222, 0x28090301440, 0x44082a00],
  decodeTemplate false 0xc00a086049005023018844802801808424482401448204212221280e0 0x88024082041090050030 [0x3090028000f, 0xa085020e0011, 0x88144421012, 0x180448222014, 0x24301480842018, 0x50884128, 0x41090604820, 0x82c00240],
  decodeTemplate false 0xc00a086049005023018844802801888424482401448204212221200e0 0x28024082041090050030 [0x3090048024000f, 0xa085020e0011, 0x280144421012, 0x448222014, 0x41884120018, 0x50604188820, 0x24090301842, 0x28082c00],
  decodeTemplate false 0xc00a086049005023018844882801808424402401448204212221280e0 0x48024082041090050030 [0x30c0018024000f, 0xa085020e0011, 0x488144820012, 0x280842128014, 0x884440222018, 0x82050900421, 0x48024090301, 0x41604],
  decodeTemplate false 0xc08a006049005023018844802801808424402481448204212221280e0 0x88024082041090050030 [0x3090048000f, 0xa005020e0011, 0xc08280144012, 0x180248421014, 0x884440222018, 0x82050604128, 0x24090301842, 0x88041820]
]

private def rows408 : List Template :=
[
  decodeTemplate false 0xc08a006049005023018844802801888424402481448204212221200e0 0x28024082041090050030 [0x3090028044000f, 0xa005020e0011, 0x144421012, 0x480248120014, 0x41884222018, 0x50604188820, 0x28090301842, 0x24082c08],
  decodeTemplate false 0xc08a006049005023018844802881808424402401448204212221280e0 0x48024082041090050030 [0x3018024000f, 0xa005020e0011, 0x288144421012, 0x480842128014, 0x884440222018, 0x24082050c08301, 0x41090604820, 0x48900],
  decodeTemplate false 0xc00a006089045023018884802821808424442401488204212241200e0 0x28084022041090050030 [0x30c0018024000f, 0x6089040e0011, 0x84a00148421012, 0x28301480842014, 0x282444120018, 0x50502888224, 0x41090820, 0x22],
  decodeTemplate false 0xc00a006089045023018884842821808424402401488204212241200e0 0x28044022041090050030 [0x30c0018024000f, 0x6089040e0011, 0x484148820012, 0x22301888440014, 0x842224018, 0x50282421, 0x28041090a00502, 0x44120],
  decodeTemplate false 0xc00a006089045023018884842821808424402441488204212201200e0 0x28024022041110090050 [0x50c0018022000f, 0x484148820011, 0x888244120012, 0xa005020e0014, 0x904282421018, 0x24090301842, 0x22041110608, 0x28440],
  decodeTemplate false 0xc08a006049005023018844802821808424402481448204212201280e0 0x88024022041090050030 [0x30a0018044000f, 0x6049000e0011, 0x88144421012, 0x502248820014, 0x24301480842018, 0x50282128, 0x41090c08220, 0x22884],
  decodeTemplate false 0xc08a006049005023018844802821888424402481448204212201200e0 0x28024022041110090050 [0x50a0048012000f, 0x24188842011, 0x144421012, 0xc083010e0014, 0x41502884220018, 0x22090900248, 0x110282440820, 0x28604],
  decodeTemplate false 0xc00a006089045023018884802801808424412441408214242221280e0 0x48084082081110050030 [0x30c0028014000f, 0x84842128011, 0x180244821012, 0x48081a00502014, 0x904480222018, 0x50301888424, 0x1106080e0, 0x82441],
  decodeTemplate false 0xc00a006089045023018884802841808424412401408214242221280e0 0x48044082081090050030 [0x30c0018024000f, 0xa005020e0011, 0x888140424012, 0x480842128014, 0x284441018, 0x81050904222, 0x44090608821, 0x48082301],
  decodeTemplate false 0xc00a006089045023018884802841808424412401488214242221200e0 0x28044082081090050030 [0x30c0018024000f, 0xa005020e0011, 0x284148821012, 0x888441222014, 0x81842424018, 0x82050608120, 0x28044090301, 0x904480],
  decodeTemplate false 0xc00a086009045023018804882841808424412401408214242221280e0 0x48044082081090050030 [0x30c0018024000f, 0xa085020e0011, 0x284441128012, 0x301488842014, 0x880140222018, 0x81050424, 0x44090600821, 0x48082904],
  decodeTemplate false 0xc00a086009045023018804882841808424412401488214242221200e0 0x28044082081090050030 [0x30c0018024000f, 0xa085020e0011, 0x284148821012, 0x301488842014, 0x880441222018, 0x81050424, 0x44090600120, 0x28082904]
]

private def rows420 : List Template :=
[
  decodeTemplate false 0xc08a006009045023018804802841808424412481408214242221280e0 0x88044082081110050030 [0x30a0048014000f, 0x284842128011, 0x180248424012, 0xc083010e0014, 0x880441222018, 0x88050502821, 0x44081110600, 0x82904],
  decodeTemplate false 0xc08a006009045023018804802841888424412481408214242221200e0 0x28044082081090050030 [0x3060088014000f, 0xa005020e0011, 0x480248821012, 0x188441222014, 0x284842120018, 0x82050301424, 0x28090904, 0x44081c08],
  decodeTemplate false 0xc00a086049005023018844882801808424412401488214202221240e0 0x28044082081090050030 [0x30c0018024000f, 0xa085020e0011, 0x280148821012, 0x301488842014, 0x82441124018, 0x50884222, 0x44090900420, 0x28081604],
  decodeTemplate false 0xc08a006049005023018844802801888424412481408214202221240e0 0x28044082081090050030 [0x30a0048014000f, 0x6049000e0011, 0x884248420012, 0x188441222014, 0x81842124018, 0x50502280821, 0x44090c08301, 0x28082],
  decodeTemplate false 0xc08a006049005023018844802881808424412401488214202221240e0 0x28044082081090050030 [0x3018024000f, 0x6049000e0011, 0x480148821012, 0x288842420014, 0x82a00441124018, 0x50884222, 0x44090c08301, 0x28081502],
  decodeTemplate false 0xc00a086049045023018804802801808424412401488214282221200e0 0x88044082081110050030 [0x30c0018024000f, 0x880148222011, 0x904280441012, 0x301480842014, 0x5020e0018, 0x88050604821, 0x44081110428, 0x82a08120],
  decodeTemplate false 0xc00a086049045023018804802801888424412401408214282221200e0 0x48024082081090050030 [0x30c0028014000f, 0xa085020e0011, 0x604188821012, 0x81842428014, 0x880441222018, 0x50480120, 0x48024090301, 0x82904240],
  decodeTemplate false 0xc00a086049045023018804882801808424412401408214202221280e0 0x48044082081090050030 [0x30c0018024000f, 0xa085020e0011, 0x44488821012, 0x280842128014, 0x880441222018, 0x82050301420, 0x90604140, 0x48081904],
  decodeTemplate false 0xc00a086049045023018804882801808424412401488214202221200e0 0x28044082081090050030 [0x30c0018024000f, 0xa085020e0011, 0x280148821012, 0x301488842014, 0x880441222018, 0x81050904420, 0x90604120, 0x28044082],
  decodeTemplate false 0xc08a046009005023018804802801808424412481448214242221280e0 0x408048084102022081090050030 [0x3060018000f, 0x102c080e0011, 0x408280144821012, 0x502880248014, 0x84900441222018, 0x50a04480128, 0x90301842424, 0x48022081],
  decodeTemplate false 0xc08a046009005023018804802801888424412481448214242221200e0 0x28084082081110050030 [0x3090048000f, 0x82c08144011, 0x84248821012, 0x188441222014, 0x3010e0018, 0x50600880120, 0x110280842424, 0x28081a04502],
  decodeTemplate false 0xc08a046009005023018804802881848424412401408214242221280e0 0x48044082081090050030 [0x3088024000f, 0xa045020e0011, 0x288140424012, 0x480842128014, 0x184441222018, 0x82050600821, 0x44090c08301, 0x48081900]
]

private def rows432 : List Template :=
[
  decodeTemplate false 0xc08a046009005023018804802881848424412401488214242221200e0 0x28044082081090050030 [0x3060088000f, 0xa045020e0011, 0x480148821012, 0x288842120014, 0x184441222018, 0x82050301424, 0x90c08240, 0x28044081900],
  decodeTemplate false 0xc08a046009005023018804842881808424412401488214202221240e0 0x28044082081090050030 [0x3088024000f, 0xa045020e0011, 0x484148821012, 0x900288441014, 0x81600842124018, 0x50c08180222, 0x44090301420, 0x28082],
  decodeTemplate false 0xc08a046009005023018804842881808424412401448214202221280e0 0x48024082081090050030 [0x3018024000f, 0xa045020e0011, 0x288144821012, 0x880441128014, 0x301484842018, 0x81050c08222, 0x48090900420, 0x24082600],
  decodeTemplate false 0xc00a006089045023018884842821808424412401408214202241280e0 0x48044022081090050030 [0x30c0018024000f, 0x6089040e0011, 0x484140821012, 0x81842128014, 0x282441018, 0x50502888224, 0x44090301420, 0x48022a00],
  decodeTemplate false 0xc00a086049045023018804802821888424412401408214282201200e0 0x48024022081090050030 [0x3048024000f, 0xa085020e0011, 0x188441220012, 0x301842428014, 0x282140821018, 0x50604880120, 0x48022090904, 0x24081c00],
  decodeTemplate false 0xc00a086049045023018804882821808424412401408214202201280e0 0x48044022081090050030 [0x30c0018024000f, 0xa085020e0011, 0x880441128012, 0x301488842014, 0x282140821018, 0x81050904420, 0x48022090604, 0x44220],
  decodeTemplate false 0xc00a086049045023018804882821808424412401488214202201200e0 0x28044022081090050030 [0x30c0018024000f, 0xa085020e0011, 0x880148420012, 0x488842220014, 0x282441120018, 0x50604821, 0x44022090301, 0x28081904],
  decodeTemplate false 0xc08a006049045023018804802821808424412401488214202281200e0 0x88044022081090050030 [0x3018024000f, 0xa005020e0011, 0x480148821012, 0x81842228014, 0x904282441018, 0x50301880420, 0x44090c08120, 0x88022604],
  decodeTemplate false 0xc08a006049045023018804802821888424412401408214202281200e0 0x48024022081090050030 [0x3088024000f, 0xa005020e0011, 0x24188441012, 0x480842228014, 0x282140821018, 0x81050904420, 0x48090604120, 0x22c08301],
  decodeTemplate false 0xc08a046009005023018804802821848424412401488214242281200e0 0x88044022081090050030 [0x3090048024000f, 0xa045020e0011, 0x880148424012, 0x282441120014, 0x600184821018, 0x81050228, 0x44022090c08301, 0x88842],
  decodeTemplate false 0xc08a046009005023018804802821848424412481408214242201280e0 0x88044022081090050030 [0x3060088014000f, 0xa045020e0011, 0x184248821012, 0x282441128014, 0x81842424018, 0x50900480220, 0x44022090c08301, 0x88],
  decodeTemplate false 0xc08a046009005023018804842821808424412401488214202281240e0 0x88044022081090050030 [0x3060018000f, 0xa045020e0011, 0x484148821012, 0x81842228014, 0x282441124018, 0x50301880420, 0x22090c08240, 0x88044900]
]

private def rows444 : List Template :=
[
  decodeTemplate false 0xc08a046009005023018804842821808424412481448214202201280e0 0x88024022081090050030 [0x3060088000f, 0xa045020e0011, 0x81c08144220012, 0x180248821014, 0x24900282441018, 0x50484128, 0x90301842420, 0x88022],
  decodeTemplate false 0xc00a086049045023018824882801808404412421408214202201280e0 0x48044022081090050030 [0x3018084000f, 0xa085020e0011, 0x280441128012, 0x488242821014, 0x604882140018, 0x50301420, 0x48090904220, 0x44022081c00],
  decodeTemplate false 0xc08a046029025043018804802801808404412401488214202281200e0 0x88024022081090050030 [0x3018084000f, 0xc080e0011, 0x81a04148420012, 0x880441228014, 0x22301480018, 0x88050602120, 0x90504240821, 0x24902280],
  decodeTemplate false 0xc08a046029025043018804802801888404412401408214202281200e0 0x48024022081090050030 [0x3028084000f, 0x5040e0011, 0x188240821012, 0x902441228014, 0x301880420018, 0x81050c08120, 0x24090602140, 0x48022a04480],
  decodeTemplate true 0xc00a006019015003008804802801808404402401408204202201200e1 0x208088028084044024102042022410210110 [0x110a0042000f, 0x88044022c00300011, 0x84601140820012, 0x2085000e1014, 0x42901480220018, 0x24210180440, 0x410880240120, 0x28102280840],
  decodeTemplate true 0xc02a006009005003018804802801808404402401428204202221200e1 0x108048028084044024082410210110 [0x11060088000f, 0x84500840222011, 0x44301480820012, 0x108c020e1014, 0xa00142420018, 0x24210180440, 0x28082410900240, 0x48280120],
  decodeTemplate true 0xc00a006019015003008804802801828404402421408204222201200e1 0x88048028084044024802410210110 [0x110c0022000f, 0x88300840422011, 0x44601880120012, 0xa005000e1014, 0x24901480242018, 0x210182440820, 0x28802410280140, 0x48084],
  decodeTemplate true 0xc00a006019015003028804802801808404422401408224202201200e1 0x88048028104044024082410210110 [0x110c0024000f, 0x44302880420011, 0x88601840120012, 0xa005000e1014, 0x24901280442018, 0x210480140822, 0x48410180220, 0x28104082],
  decodeTemplate true 0xc00a026019015023008804802801808404402401408204202201200e1 0x408048028084044024022410210110 [0x110c0022000f, 0x24502280840011, 0x44601880120012, 0x4083000e1014, 0x84901240420018, 0x210180440820, 0x28410a02140, 0x48022480],
  decodeTemplate true 0xc04a006009005003018804802801828404402421448204222241200e1 0x88048028084802410210110 [0x11060088000f, 0x182840224011, 0x28c04301012, 0x48900280422014, 0x480242120018, 0x8022105000e1, 0x88410a00144, 0x84440820],
  decodeTemplate true 0xc04a006009005003018804802841828404402421448204222201200e1 0x108048028024802410210110 [0x110a0044000f, 0x48900284422011, 0x28c04301012, 0x480242120014, 0x600144820018, 0x8022105000e1, 0x410182840220, 0x108024880],
  decodeTemplate true 0xc04a006009005003018804802801828404422401448224202241200e1 0x88048028084202410210110 [0x11060088000f, 0x88900442224011, 0x28c04301012, 0xa005000e1014, 0x280144822018, 0x210182840420, 0x84410240120, 0x48202480]
]

private def rows456 : List Template :=
[
  decodeTemplate true 0xc04a006009005003018804802841828404422401408224202201240e1 0x88048028044202410210110 [0x11048084022000f, 0x28900284442011, 0x48c04301012, 0xa005000e1014, 0x600880124018, 0x44210182420, 0x88410240822, 0x202140],
  decodeTemplate true 0xc04a006009005023018804802801808404402421448224202241200e1 0x108048028084082410210110 [0x11028044000f, 0x48502880224011, 0x28c04301012, 0x180242420014, 0x480144822018, 0x2109000e1, 0x82410a00120, 0x108084600840],
  decodeTemplate true 0xc04a006009005023018804802801848404402421408224202241200e1 0x208048028044082410210110 [0x11060084000f, 0x48502880224011, 0x28c04301012, 0x480242120014, 0xa000e1018, 0x210184440822, 0x410280140, 0x208044082900420],
  decodeTemplate true 0xc04a006009005023018804802841808404402421408224202201240e1 0x108048028044082410210110 [0x11060084000f, 0x28502284011, 0x48c04301012, 0x108a000e1014, 0x480242124018, 0x210180440822, 0x44082410900220, 0x880140420],
  decodeTemplate true 0xc04a006009005023018804802841808404402421448224202201200e1 0x108048028024082410210110 [0x11088044022000f, 0x28502284840011, 0x48c04301012, 0x180242420014, 0x600144822018, 0x2109000e1, 0x82410a00120, 0x108024480],
  decodeTemplate true 0xc04a006029025003018804802801808404402401448204202241200e1 0x108048028084022410210110 [0x11088024042000f, 0x48602180820011, 0x28c04301012, 0xa005000e1014, 0x902440224018, 0x22210480144, 0x410280840120, 0x108084],
  decodeTemplate true 0xc00a006019015003008804802841828404402421448244222201200e1 0x88048028404802410210110 [0x110a0048000f, 0x284840422011, 0x28601880144012, 0x88500242014, 0xc003000e1018, 0x210182440824, 0x48410901220, 0x404802120],
  decodeTemplate true 0xc00a006019015003008804802841828404442421408204222201240e1 0x88048028804802410210110 [0x110c0022000f, 0x28a00182444011, 0x48601880124012, 0x901480242014, 0x284840422018, 0x8022105000e1, 0x88410300820, 0x804140],
  decodeTemplate true 0xc00a006019015003008804802841828404442421408244222201200e1 0x88048028104802410210110 [0x110c0022000f, 0x28a00182444011, 0x88601840120012, 0x901480242014, 0x284140422018, 0x8022105000e1, 0x48410300824, 0x104880],
  decodeTemplate true 0xc00a006019015003008804802841828444402421408204222201240e1 0x88048028404802410210110 [0x110a0044000f, 0x284140422011, 0x48601880124012, 0x88500242820014, 0x4048023000e1018, 0x28210c00182, 0x410901220, 0x480844],
  decodeTemplate true 0xc00a006019015003008844802801828404402421448204222241200e1 0x88048028404802410210110 [0x110a0044000f, 0x48c00182224011, 0x88601144820012, 0x300840422014, 0x901480242018, 0x8022105000e1, 0x410884120, 0x28404280],
  decodeTemplate true 0xc00a006019015003008844802801828404442421408204222241200e1 0x88048028104802410210110 [0x110a0048000f, 0x48c00182224011, 0x88601140820012, 0x300840422014, 0x901280444018, 0x8022105000e1, 0x410884242120, 0x28104]
]

private def rows468 : List Template :=
[
  decodeTemplate true 0xc00a006019015003048804802801828404442421408244222201200e1 0x88048028084802410210110 [0x110c0022000f, 0x48304880422011, 0x88601140824012, 0x28901480242014, 0xa00182444018, 0x8022105000e1, 0x410280840120, 0x84],
  decodeTemplate true 0xc00a006019015003048804842801828404402421408244222201200e1 0x88048028044802410210110 [0x110c0022000f, 0x88304840422011, 0x44601880120012, 0xa005000e1014, 0x901484242018, 0x210182440824, 0x28802410280140, 0x48],
  decodeTemplate true 0xc00a006019015003048804842801828444402421408204222201200e1 0x88048028024802410210110 [0x110c0022000f, 0x48304880422011, 0x88601844120012, 0xa005000e1014, 0x901484242018, 0x210182440820, 0x24802410280140, 0x28],
  decodeTemplate true 0xc00a006019015003048844802801828404442421408204222201200e1 0x88048028024802410210110 [0x110c0022000f, 0x88304840422011, 0x48601884120012, 0x28901480242014, 0xa00182444018, 0x8022105000e1, 0x410280140820, 0x24],
  decodeTemplate true 0xc00a046019015003008804802801828404442421408204222201240e1 0x88048028084802410210110 [0x110c0028000f, 0x88a04140422011, 0x601840124012, 0x28901480242014, 0x182444220018, 0x8022105000e1, 0x48084410300820, 0x880],
  decodeTemplate true 0xc00a046019015003008804842801828404402421408204222201240e1 0x88048028044802410210110 [0x110c0022000f, 0x88a04140422011, 0x48601880124012, 0x8025000e1014, 0x901484242018, 0x210182440820, 0x28410300840, 0x44280],
  decodeTemplate true 0xc00a046019015003008804842801828404402421448204222201200e1 0x88048028024802410210110 [0x110c0022000f, 0x48a04422011, 0x28601880144012, 0x8025000e1014, 0x901484242018, 0x210182440820, 0x88024410300840, 0x280120],
  decodeTemplate true 0xc00a046019015043008804802801828404402421408204222201200e1 0x88048028024802410210110 [0x11048084022000f, 0x88504242820011, 0x48601880120012, 0xc003000e1014, 0xa04182440018, 0x210901422, 0x24802410280140, 0x28],
  decodeTemplate true 0xc00a006019015043028804802801808444422401408224202241200e1 0x108048028084082410210110 [0x11088024042000f, 0x48504280822011, 0x28601180844012, 0xc003020e1014, 0x901442224018, 0x210480120, 0x82410a00140, 0x108084],
  decodeTemplate true 0xc00a006019015043028804802841808444422401408224202201200e1 0x88048028024082410210110 [0x110a0042000f, 0x48504880220011, 0x88601844120012, 0xc003020e1014, 0x901284442018, 0x210480140822, 0x24410180240, 0x28082],
  decodeTemplate true 0xc00a006019015043028844802801808404422441408224202201200e1 0x88048028024082410210110 [0x11028084042000f, 0x48082504220011, 0x601884120012, 0xc003020e1014, 0x480244822018, 0x88024210901442, 0x28410a00180, 0x140],
  decodeTemplate true 0xc00a046019015043028804802801808404422401408224202201200e1 0x88048028024082410210110 [0x110c0022000f, 0x88504240822011, 0x24601880140012, 0x3020e1014, 0xa04180442018, 0x48082210901420, 0x410280840120, 0x28480]
]

private def rows480 : List Template :=
[
  decodeTemplate true 0xc04a006019015003028804802801808404422401448224202241200e1 0x108048028084082410210110 [0x11088024042000f, 0x28c04302011, 0x84601840120012, 0xa005000e1014, 0x180442224018, 0x210480144822, 0x48410901280, 0x108082],
  decodeTemplate true 0xc04a006019015003028804802801808404422441408224202201240e1 0x108048028084082410210110 [0x110a0048000f, 0x28c04302011, 0x48601880124012, 0x901280442014, 0x180244420018, 0x2105000e1, 0x84410140822, 0x108082840220],
  decodeTemplate true 0xc04a006019015003028804802801848404422401408224202241200e1 0x808048028044082410210110 [0x11088024042000f, 0x28c04302011, 0x601184840012, 0xa005000e1014, 0x901442224018, 0x210480140822, 0x808044410280120, 0x48082],
  decodeTemplate true 0xc04a006019015003028804802801848404422441408224202201200e1 0x88048028024082410210110 [0x11088042000f, 0x28c04302011, 0x601184840012, 0x88901442220014, 0x480244120018, 0x2105000e1, 0x410280140822, 0x48024082a00],
  decodeTemplate true 0xc04a026019015023048804802801808404402401408204202201200e1 0x88048028024022410210110 [0x11048084022000f, 0x48304880420011, 0x601180820012, 0x5020e1014, 0xc04240120018, 0x88022210901440, 0x24410a02140, 0x28280],
  decodeTemplate true 0xc08a046029025043088804802801808404402401408204202201200e1 0x28024022410210110 [0x11028084042000f, 0x602880120011, 0x3080e1012, 0x902440220014, 0x504240820018, 0x22210c08140, 0x28410a04180, 0x24480],
  decodeTemplate true 0xc08a006009005003018804802881848404422441408224242201280e1 0x48804082410210110 [0x11060088000f, 0x480244128011, 0xc08301012, 0x288140822014, 0xa005000e1018, 0x48082210900424, 0x410184840220, 0x804442],
  decodeTemplate true 0xc08a006009005003018804802881848404422441488224242201200e1 0x28804082410210110 [0x11060088000f, 0x82c08244120011, 0x301840424012, 0x900288442014, 0xa005000e1018, 0x210480148822, 0x410184220, 0x28804],
  decodeTemplate true 0xc08a006009005003018804802881848444422401408224242201280e1 0x48204082410210110 [0x11048024000f, 0x900288424011, 0xc08301012, 0xa00442128014, 0x2045000e1018, 0x48210184822, 0x82410844220, 0x600880140],
  decodeTemplate true 0xc08a006009005043018804802841888444422401408224202281200e1 0x48024082410210110 [0x11048024000f, 0x504880228011, 0x24c08301012, 0xa00188442014, 0x284140420018, 0x2109000e1, 0x82410844120, 0x48600822],
  decodeTemplate true 0xc08a006009005043018804802841888444422481408224202201200e1 0x28024082410210110 [0x11060088000f, 0x504248822011, 0x24c08301012, 0x188442220014, 0x284140420018, 0x2109000e1, 0x82410844120, 0x28a00480],
  decodeTemplate true 0xc08a006009005003018804802841828404402421448244222201280e1 0x48404802410210110 [0x110a0044000f, 0x48900284422011, 0xc08301012, 0x480242128014, 0x600880144018, 0x8022105000e1, 0x410182824, 0x404840220]
]

private def rows492 : List Template :=
[
  decodeTemplate true 0xc08a006009005003018804802841828404442421488204222281240e1 0x88804802410210110 [0x11060088000f, 0x182840228011, 0x88301444820012, 0xa005000e1014, 0x900284422018, 0x210c08124, 0x802410148, 0x804480242],
  decodeTemplate true 0xc08a006009005003018804802841828404442421408244222201280e1 0x48104802410210110 [0x11060084000f, 0x48900284422011, 0x301880444012, 0x480242128014, 0xa005000e1018, 0x210182824, 0x802410140220, 0x104c08],
  decodeTemplate true 0xc08a006009005003018804802841828404442421488244222281200e1 0x88104802410210110 [0x11060088000f, 0x182444228011, 0x301480824012, 0xc08242120014, 0x900284422018, 0x8022105000e1, 0x410a00148, 0x88104840],
  decodeTemplate true 0xc08a006009005003018804802841828444402421488204222281240e1 0x88404802410210110 [0x11060088000f, 0x182440228011, 0x301480844012, 0xa005000e1014, 0x900284422018, 0x210c08124, 0x802410148, 0x88404242820],
  decodeTemplate true 0xc08a006009005003018804842801828444402421488204222281240e1 0x88204802410210110 [0x11028044082000f, 0x900484228011, 0xc08301012, 0xa00148422014, 0x880242124018, 0x8022105000e1, 0x204410182, 0x88600844],
  decodeTemplate true 0xc08a006009005003018804842881828444402421488204222201240e1 0x28204802410210110 [0x11060082000f, 0x288844422011, 0xc08301012, 0xa005000e1014, 0x900484242018, 0x210880440124, 0x802410148220, 0x28204182],
  decodeTemplate true 0xc08a006009005003018804842881828444402421408204222241280e1 0x48104802410210110 [0x11060088000f, 0xc08182224011, 0x48301484820012, 0x288140422014, 0xa005000e1018, 0x210844128, 0x410900242, 0x104802440],
  decodeTemplate true 0xc08a006009005003018804842881828444402421488204222241200e1 0x28104802410210110 [0x11060082000f, 0xc08182224011, 0x28301844012, 0x900288422014, 0x484242120018, 0x8022105000e1, 0x410a00148, 0x104880440],
  decodeTemplate true 0xc08a006009005043018804802881828404402421408244222201280e1 0x48044802410210110 [0x11060084000f, 0x802504288011, 0x44c08301012, 0x480242128014, 0xa00140422018, 0x2109000e1, 0x48410182824, 0x880440220],
  decodeTemplate true 0xc08a006009005043018804802881828404402421488244222201200e1 0x28044802410210110 [0x11060084000f, 0x28504880242011, 0x44c08301012, 0x900288422014, 0x182440220018, 0x210480148824, 0x410a000e1, 0x802120],
  decodeTemplate true 0xc08a006009005043018804802881828444402421408204222241280e1 0x48084802410210110 [0x11060088000f, 0x504288820011, 0xc08140224012, 0x480242128014, 0x301844422018, 0x2109000e1, 0x48410a00182, 0x84802440],
  decodeTemplate true 0xc08a006009005043018804802881828444402421488204222241200e1 0x28084802410210110 [0x110a0048000f, 0x504242820011, 0xc08224012, 0x301880422014, 0x6009000e1018, 0x84802210148, 0x28410182844, 0x288440120]
]

private def rows504 : List Template :=
[
  decodeTemplate true 0xc08a006009005043018804802841828404402421408244222201280e1 0x48044802410210110 [0x11060084000f, 0x504880242011, 0xc080e1012, 0xa00140422014, 0x182440220018, 0x44802210480128, 0x48410900284, 0x301824],
  decodeTemplate true 0xc08a006009005043018804802841828404402421488244222281200e1 0x88044802410210110 [0x11060084000f, 0x504880228011, 0xc080e1012, 0x88301422014, 0x900480242018, 0x210182440824, 0x802410284148, 0x44a00120],
  decodeTemplate true 0xc08a006009005043018804802841828444402421408204222201280e1 0x48024802410210110 [0x11060082000f, 0x504880242011, 0xc080e1012, 0x48301422014, 0x24a00182440018, 0x210480844128, 0x410900284, 0x802140220],
  decodeTemplate true 0xc08a006009005043018804802841828444402421488204222281200e1 0x88024802410210110 [0x11060082000f, 0x504880228011, 0xc080e1012, 0xa00148422014, 0x24900480242018, 0x210182440, 0x88410301844, 0x802284120],
  decodeTemplate true 0xc08a006009005043018844802801828404402421488204222281200e1 0x88024802410210110 [0x11028044082000f, 0x504840228011, 0x24c08301012, 0x88900422014, 0x480242120018, 0x8022100e1, 0x410a00182, 0x600884148],
  decodeTemplate true 0xc08a006009005043018844802881828404402421408204222241280e1 0x48044802410210110 [0x110a0044000f, 0x504288840011, 0xc08140224012, 0x480242128014, 0x301884422018, 0x2109000e1, 0x44410182820, 0x48802600],
  decodeTemplate true 0xc08a006009005043018844802881828404402421488204222241200e1 0x28044802410210110 [0x110a0048000f, 0x504242820011, 0xc08224012, 0x301840422014, 0x6009000e1018, 0x210884148, 0x28044410182, 0x802288440120],
  decodeTemplate true 0xc08a006009045003018804802881828404442421408204222241280e1 0x48084802410210110 [0x11060082000f, 0xc08182224011, 0x301880444012, 0x288140422014, 0xa005000e1018, 0x210480840128, 0x410904242, 0x48084802],
  decodeTemplate true 0xc08a006009045003018804802881828404442421488204222241200e1 0x28084802410210110 [0x11060082000f, 0x802480148224011, 0x28301880444012, 0x288840422014, 0x904242018, 0x2105000e1, 0x84410a00120, 0xc08182],
  decodeTemplate true 0xc08a006009045003018804802841828404442421408204222201280e1 0x48024802410210110 [0x11048084022000f, 0x284140422011, 0x301444820012, 0x500880242014, 0x6009040e1018, 0x24210c08182, 0x410a00128, 0x48802],
  decodeTemplate true 0xc08a006009045003018804802841828404442421488204222281200e1 0x88024802410210110 [0x11060088000f, 0x182444228011, 0x24c08301012, 0x88500242820014, 0x284840422018, 0x2109040e1, 0x410a00148, 0x802480120],
  decodeTemplate true 0xc08a006009045003018804842801828404402421488204222281200e1 0x88024802410210110 [0x11060088000f, 0x182440228011, 0x24c08301012, 0xa00148422014, 0x484242820018, 0x8022105000e1, 0x410904280, 0x88840120]
]

private def rows516 : List Template :=
[
  decodeTemplate true 0xc08a006009045003018804842881828404402421408204222241280e1 0x48044802410210110 [0x11060084000f, 0xc08182224011, 0x48301484820012, 0x288140422014, 0xa005000e1018, 0x210880440128, 0x410904242, 0x44802],
  decodeTemplate true 0xc08a006009045003018804842881828404402421488204222241200e1 0x28044802410210110 [0x11060084000f, 0xc08182224011, 0x28301880440012, 0x288422014, 0x904242018, 0x8022105000e1, 0x44410a00120, 0x484148820],
  decodeTemplate true 0xc08a006049045003018804802801828404402421488204222281200e1 0x88024802410210110 [0x110a0048000f, 0x604148820011, 0xc080e1012, 0x182440228014, 0x301880422018, 0x88024210500840, 0x410904242, 0x802280120],
  decodeTemplate true 0xc08a006049045003018804802881828404402421408204222201280e1 0x48024802410210110 [0x110a0044000f, 0x604880128011, 0x24c08301012, 0x288140422014, 0x904480242018, 0x8022105000e1, 0x410182840220, 0x48820],
  decodeTemplate true 0xc08a006049045003018804802881828404402421488204222201200e1 0x28024802410210110 [0x11088044022000f, 0x604148820011, 0x24c08301012, 0x288840422014, 0x904480242018, 0x8022105000e1, 0x28410a00182, 0x120],
  decodeTemplate true 0xc08a006009005003018804802841828444422401488224242281200e1 0x88104202410210110 [0x11060088000f, 0x900442228011, 0x88301424012, 0xc08182240014, 0x500284822018, 0x1042100e1, 0x410a00148, 0x202480844120],
  decodeTemplate true 0xc08a006009005003018804842801828444422401488224202281240e1 0x88204202090050030 [0x3090028000f, 0x202484148011, 0x204c080e1012, 0x182228014, 0x301844420018, 0x50600880124, 0x90a00442, 0x88500240822],
  decodeTemplate true 0xc08a006009005003018804842801828444422481408224202201240e1 0x28204202090050030 [0x30a0050000f, 0x484248822011, 0x6009000e1012, 0x28301880442014, 0x182844220018, 0x50c08280124, 0x202090140420, 0x204],
  decodeTemplate true 0xc08a006009005003018804842801828444422481408224202241280e1 0x88104202410210110 [0x11028042000f, 0xc08140224011, 0x301484012, 0x500248822014, 0x2029000e1018, 0x210880442128, 0x88104410a00, 0x600182844],
  decodeTemplate true 0xc08a006009005003018804842881828444422401408224202241280e1 0x48104202410210110 [0x11060088000f, 0xc08182224011, 0x48301420012, 0x900288442014, 0xa005000e1018, 0x210844128, 0x104410240822, 0x202484140],
  decodeTemplate true 0xc08a006009005043018804802801828444422481408224202241280e1 0x88084202410210110 [0x11060088000f, 0x504248822011, 0x84c08301012, 0x280442128014, 0x480140224018, 0x2109000e1, 0x88202410844, 0xa00182420],
  decodeTemplate true 0xc08a006009005043018804802881828444422401408224202241280e1 0x48084202410210110 [0x11088024042000f, 0x504288822011, 0x84c08301012, 0xa00442128014, 0x480140224018, 0x2109000e1, 0x202410844, 0x48600182]
]

private def rows528 : List Template :=
[
  decodeTemplate true 0xc08a006009005043018804802881828444422401488224202241200e1 0x28084202410210110 [0x110a0042000f, 0x504288822011, 0xc08224012, 0x28301880442014, 0x6009000e1018, 0x84210148, 0x410182240, 0x202480844120],
  decodeTemplate true 0xc08a006009005043018804802841828444422401488224202281200e1 0x88024202410210110 [0x110a0048000f, 0x504880228011, 0x24c08301012, 0x600148822014, 0x284442120018, 0x210182844420, 0x2024109000e1, 0x88240],
  decodeTemplate true 0xc08a006009005043018804802841828444422481408224202201280e1 0x88024202410210110 [0x11060088000f, 0x504248822011, 0x24c08301012, 0x202480128014, 0x284140420018, 0x2109000e1, 0x410182844220, 0x88a00442],
  decodeTemplate true 0xc08a006009005043018844802801828404422481408224202241280e1 0x88044202410210110 [0x110a0048000f, 0x504248822011, 0x44c08301012, 0x280442128014, 0x182840224018, 0x210884140420, 0x2024109000e1, 0x88600],
  decodeTemplate true 0xc08a006009005043018844802881828404422401408224202241280e1 0x48044202410210110 [0x11060084000f, 0x504288822011, 0x44c08301012, 0xa00442128014, 0x480140224018, 0x2109000e1, 0x48202410884, 0x182240420],
  decodeTemplate true 0xc08a006009005043018844802881828404422401488224202241200e1 0x28044202410210110 [0x11024042000f, 0x504288822011, 0xc08224012, 0x28301442014, 0x6009000e1018, 0x210884148, 0x44410a00182, 0x202480840120],
  decodeTemplate true 0xc08a006009005043018844802801828404422441488224202281200e1 0x88024202410210110 [0x11028084042000f, 0x504228011, 0xc08244120012, 0x202480148014, 0x301884442018, 0x2109000e1, 0x24410a00182, 0x88600822],
  decodeTemplate true 0xc08a006009005043018844802881828404422441408224202201280e1 0x48024202410210110 [0x11060084000f, 0x504288822011, 0x24c08301012, 0xa00442128014, 0x182244420018, 0x2109000e1, 0x410884140220, 0x48202480],
  decodeTemplate true 0xc08a006009005043018844802881828404422441488224202201200e1 0x28024202410210110 [0x11048084022000f, 0x504288822011, 0xc08244120012, 0x202148420014, 0x301884442018, 0x2109000e1, 0x24410a00182, 0x28600],
  decodeTemplate true 0xc08a006049005003018804802801828444422481408224202201280e1 0x88024202410210110 [0x110a0042000f, 0x604182011, 0x24c08280140012, 0x500248822014, 0x301880442018, 0x210480844128, 0x2024109000e1, 0x88220],
  decodeTemplate true 0xc08a006049005003018804802881828444422401408224202201280e1 0x48024202410210110 [0x11048022000f, 0x604140822011, 0x24c08301012, 0x900288442014, 0xa005000e1018, 0x210182844420, 0x410880240128, 0x48202],
  decodeTemplate true 0xc08a006049005003018804802801828444422401488224202281240e1 0x88084202410210110 [0x11088024042000f, 0x604148822011, 0x84c08301012, 0x182228014, 0xa005000e1018, 0x88210442124, 0x410280844, 0x202900480]
]

private def rows540 : List Template :=
[
  decodeTemplate true 0xc08a006049005003018804802801828444422481408224202201240e1 0x28084202410210110 [0x11048022000f, 0x604140822011, 0x84c08301012, 0x28900280442014, 0xa005000e1018, 0x210182844420, 0x410880248124, 0x202],
  decodeTemplate true 0xc08a006049005003018804802881828444422401488224202201240e1 0x28084202410210110 [0x11088024042000f, 0x604148822011, 0x84c08301012, 0x900288442014, 0xa005000e1018, 0x210480124, 0x410182844220, 0x28202],
  decodeTemplate true 0xc08a006049005003018844802801828404422401488224202281240e1 0x88044202410210110 [0x110a0048000f, 0x604148822011, 0x44c08301012, 0x182840228014, 0x2025000e1018, 0x88210442124, 0x410884240, 0x900280420],
  decodeTemplate true 0xc08a006049005003018844802801828404422481408224202201240e1 0x28044202410210110 [0x110a0042000f, 0x28604182840011, 0x44c08301012, 0x900442220014, 0x2025000e1018, 0x210480124, 0x410884248, 0x280140822],
  decodeTemplate true 0xc08a006049005003018844802881828404422401488224202201240e1 0x28044202410210110 [0x110a0042000f, 0x28604182840011, 0x44c08301012, 0x500288822014, 0x2029000e1018, 0x210442124, 0x410884148220, 0x480240],
  decodeTemplate true 0xc08a006049005003018844802801828404422401448224202281200e1 0x48024202410210110 [0x11028084042000f, 0x48604182011, 0x24c08301012, 0x900442228014, 0xa005000e1018, 0x210480144822, 0x410884240120, 0x202],
  decodeTemplate true 0xc08a006049005003018844802801828404422481448224202201280e1 0x88024202410210110 [0x11028084042000f, 0x604182011, 0xc08144220012, 0x500248822014, 0x301884442018, 0x210480128, 0x2024109000e1, 0x88024a00],
  decodeTemplate true 0xc08a006049005003018844802881828404422401448224202201280e1 0x48024202410210110 [0x11048084022000f, 0x48604182011, 0x24c08301012, 0x900288442014, 0xa005000e1018, 0x210144822, 0x410884240128, 0x202420],
  decodeTemplate true 0xc08a006049045003018804802801828404422401488224202281200e1 0x88024202410210110 [0x11028084042000f, 0x604148822011, 0x24c08301012, 0x880442228014, 0xa005000e1018, 0x210904480, 0x410182240, 0x88202120],
  decodeTemplate true 0xc08a006049045003018804802801828404422481408224202201280e1 0x88024202410210110 [0x110a0042000f, 0x604182840011, 0x24c08280140012, 0x500248822014, 0x301880442018, 0x210480128, 0x2024109040e1, 0x88220],
  decodeTemplate true 0xc08a006049045003018804802881828404422401408224202201280e1 0x48024202410210110 [0x11048084022000f, 0x604140822011, 0x24c08301012, 0x288442014, 0xa005000e1018, 0x48210904420, 0x202410880128, 0x182240],
  decodeTemplate true 0xc08a006049045003018804802881828404422401488224202201200e1 0x28024202410210110 [0x11088024042000f, 0x604148822011, 0x24c08301012, 0x288442120014, 0xa005000e1018, 0x28210904480, 0x410182840220, 0x202]
]

private def rows552 : List Template :=
[
  decodeTemplate true 0xc08a006009045023018804802881808404402441408224242201280e1 0x48084042410210110 [0x11060084000f, 0x480244128011, 0x84c08301012, 0x288440822014, 0xa005020e1018, 0x42210904, 0x410880140220, 0x48180424],
  decodeTemplate true 0xc08a006009045023018804802881808404402441488224242201200e1 0x28084082410210110 [0x110a0048000f, 0x28502880244011, 0x84c08301012, 0x288440120014, 0x6009040e1018, 0x82210148424, 0x410180822, 0x840220],
  decodeTemplate true 0xc08a006009045023018804802841808404442481408224202201280e1 0x88024042410210110 [0x11060084000f, 0x480248822011, 0x301880444012, 0x42c08180220014, 0x284140420018, 0x2109040e1, 0x410a00128, 0x88024502],
  decodeTemplate true 0xc08a006009045023018804802841888404442481408224202201200e1 0x28024042410210110 [0x11060084000f, 0x480248120011, 0x28301880444012, 0xc08140220014, 0x284822018, 0x2105020e1, 0x24042410a00188, 0x904420],
  decodeTemplate true 0xc08a006009045023018804802801888404442421408224202241200e1 0x28084082410210110 [0x11060084000f, 0x502880224011, 0x84c08301012, 0x188242420014, 0xa000e1018, 0x28210904480, 0x410280140822, 0x82444120],
  decodeTemplate true 0xc08a006009045023018804802881808404442421408224202241280e1 0x48084082410210110 [0x11060088000f, 0x502288840011, 0xc080e1012, 0x480242128014, 0x301444822018, 0x48082210904420, 0x84410a00140, 0x180224],
  decodeTemplate true 0xc08a006009045023018804802841808404402421408224242201280e1 0x48044082410210110 [0x11060084000f, 0x44502880220011, 0x48301424012, 0xc080e1014, 0x904480242018, 0x82210440128, 0x410284140822, 0xa00180],
  decodeTemplate true 0xc08a006009045023018804802841808404402421488224242281200e1 0x88044082410210110 [0x110a0048000f, 0x44502880228011, 0xc08301012, 0x82600148014, 0x180242424018, 0x2109040e1, 0x410284840120, 0x88440822],
  decodeTemplate true 0xc08a006009045023018804802841808404442421408224202201280e1 0x48024082410210110 [0x11060084000f, 0x48502880220011, 0x301444012, 0x480242128014, 0xa000e1018, 0x82210904420, 0x410284140822, 0x24c08180],
  decodeTemplate true 0xc08a006009045023018804802841808404442421488224202281200e1 0x88024082410210110 [0x11060084000f, 0x502880228011, 0xc08284120012, 0x480148822014, 0x82301444018, 0x2109040e1, 0x24410180242, 0x88a00420],
  decodeTemplate true 0xc08a006009045023018804802841888404442421408224202281200e1 0x48024082410210110 [0x11060088000f, 0x502840228011, 0xc080e1012, 0x188242420014, 0x301444822018, 0x48210904480, 0x410284120, 0x24082a00140],
  decodeTemplate true 0xc08a006049005023018804802801808444402421488224202281240e1 0x88084082410210110 [0x11028044000f, 0x604180822011, 0x84c08301012, 0x502880228014, 0x480242124018, 0x2109000e1, 0x88410844, 0x82a00148420]
]

private def rows564 : List Template :=
[
  decodeTemplate true 0xc08a006049005023018804802801888444402421408224202281240e1 0x48084082410210110 [0x11028044000f, 0x604140822011, 0x84c08301012, 0x502880228014, 0x480242124018, 0x2109000e1, 0x410188844, 0x48082a00420],
  decodeTemplate true 0xc08a006049005023018804802801848444402421488224202281200e1 0x88024082410210110 [0x110a0048000f, 0x82604148011, 0x24c08301012, 0x502880228014, 0x184242420018, 0x2109000e1, 0x410280844120, 0x88440822],
  decodeTemplate true 0xc08a006049005023018804802881848444402421408224202201280e1 0x48024082410210110 [0x11088044022000f, 0x604140822011, 0x24c08301012, 0x502288014, 0x184242420018, 0x2109000e1, 0x82410844128, 0x48a00480],
  decodeTemplate true 0xc08a006049005023018804802881848444402421488224202201200e1 0x28024082410210110 [0x11088044022000f, 0x604148822011, 0x24c08301012, 0x502288014, 0x184242420018, 0x2109000e1, 0x82410844120, 0x28a00480],
  decodeTemplate true 0xc08a006049005023018844802801888404402421448224202281200e1 0x48024082410210110 [0x11028044000f, 0x604188822011, 0x24c08301012, 0x502840228014, 0x884242420018, 0x2109000e1, 0x82410a00144, 0x48480120],
  decodeTemplate true 0xc08a006049005023018844802881808404402421448224202201280e1 0x48024082410210110 [0x11044022000f, 0x82604840128011, 0x24c08301012, 0xa005020e1014, 0x884242420018, 0x210480144822, 0x410900288, 0x48180],
  decodeTemplate true 0xc08a006049045023018804802801808404402421488224202281200e1 0x88024082410210110 [0x11028044000f, 0x88604822011, 0x24c08301012, 0x502880228014, 0x180242420018, 0x2109040e1, 0x82410a00148, 0x480840120],
  decodeTemplate true 0xc08a006049045023018804802801888404402421408224202281200e1 0x48024082410210110 [0x11028044000f, 0x604188840011, 0x24c08301012, 0x502880228014, 0x904242420018, 0x2100e1, 0x48082410a00120, 0x480140822],
  decodeTemplate true 0xc08a006049045023018804802881808404402421408224202201280e1 0x48024082410210110 [0x110a0044000f, 0x82604840128011, 0x24c08301012, 0x502288014, 0x880242420018, 0x2109040e1, 0x48410180822, 0x480140220],
  decodeTemplate true 0xc08a006049045023018804802881808404402421488224202201200e1 0x28024082410210110 [0x11088044022000f, 0x604148822011, 0x24c08301012, 0x502288840014, 0x180242420018, 0x2109040e1, 0x82410a00120, 0x28480],
  decodeTemplate true 0xc08a046009005023018804802801888404402421448224242281200e1 0x48084082410210110 [0x11060088000f, 0x48a04502011, 0xc080e1012, 0x900480228014, 0x82301840424018, 0x210188440822, 0x84410242120, 0x280144],
  decodeTemplate true 0xc08a046009005023018804802801808404442421488224202281240e1 0x88084082410210110 [0x11028084042000f, 0x88a04502011, 0xc080e1012, 0x900480228014, 0x82301444018, 0x84210148822, 0x410880242124, 0x600180]
]

private def rows576 : List Template :=
[
  decodeTemplate true 0xc08a046009005023018804802801888404442421408224202281240e1 0x48084082410210110 [0x11028084042000f, 0x48a04502011, 0x84c08301012, 0x480140228014, 0x82900444018, 0x2100e1, 0x410880242124, 0x600188822],
  decodeTemplate true 0xc08a046009005023018804802801848404402421488224242281200e1 0x88044082410210110 [0x11060088000f, 0x88a04502011, 0xc080e1012, 0x82900440228014, 0x301840424018, 0x210480148822, 0x410184242, 0x44280120],
  decodeTemplate true 0xc08a046009005023018804802881848404402421488224242201200e1 0x28044082410210110 [0x11060084000f, 0x28a04502011, 0xc080e1012, 0x288440120014, 0x301880424018, 0x210480148822, 0x410184242, 0x44082900220],
  decodeTemplate true 0xc08a046009005023018804802801848404442421488224202281200e1 0x88024082410210110 [0x11028084042000f, 0x88a04502011, 0xc080e1012, 0x900480228014, 0x301444822018, 0x24210880148, 0x410184242, 0x82600120],
  decodeTemplate true 0xc08a046009005023018804802881848404442421408224202201280e1 0x48024082410210110 [0x11060088000f, 0x48a04502011, 0xc080e1012, 0x480242128014, 0x301444822018, 0x210184840420, 0x24410900288, 0x82140220],
  decodeTemplate true 0xc08a046009005023018804802881848404442421488224202201200e1 0x28024082410210110 [0x11060088000f, 0x28a04502011, 0xc080e1012, 0x480242120014, 0x301444822018, 0x82210148420, 0x24410900288, 0x184840220],
  decodeTemplate true 0xc08a046009005023018804842801888404402421448224202281200e1 0x48024082410210110 [0x11060084000f, 0x48a04502011, 0xc080e1012, 0x82900440228014, 0x301484822018, 0x210880144420, 0x410280120, 0x24188242],
  decodeTemplate true 0xc08a046009005023018804842881808404402421448224202201280e1 0x48024082410210110 [0x11060084000f, 0x48a04502011, 0xc080e1012, 0x900288420014, 0x301484822018, 0x210880440128, 0x82410144220, 0x24180242],
  decodeTemplate true 0xc08a046029025043018804802801808404402401488204202281200e1 0x88024022410210110 [0x11028084042000f, 0x602148820011, 0x504880228012, 0x22c08301014, 0xa04480120018, 0x2109020e1, 0x24410180240, 0x88440],
  decodeTemplate true 0xc00a006019015003008804882841808484402401428224242201280e1 0x208044082410210110 [0x11088044022000f, 0x44300488822011, 0x601180848012, 0xa005000e1014, 0x82901240424018, 0x210c00142, 0x410284128, 0x208],
  decodeTemplate true 0xc00a006019015003088804882841808484402401428224242201200e1 0x28044202410210110 [0x110a0044000f, 0x308880424011, 0x601848120012, 0x901488240014, 0x500284822018, 0x210c000e1, 0x410142220, 0x28044202180],
  decodeTemplate true 0xc00a006019015003008804882841808484442401428224202281240e1 0x108804202410210110 [0x110c0024000f, 0x180444228011, 0x601848124012, 0x300488822014, 0x901284420018, 0x8042105000e1, 0x410a00142, 0x108202880]
]

private def rows588 : List Template :=
[
  decodeTemplate true 0xc00a006019015003088804882841808484442401428224202201240e1 0x28804082410210110 [0x110a0042000f, 0x308880444011, 0x601848124012, 0x901488220014, 0xc00284142018, 0x8042105000e1, 0x410180240822, 0x28082],
  decodeTemplate true 0xc00a086019015003008804882841808404442401428224202201240e1 0x28804202410210110 [0x11088024042000f, 0x300444822011, 0x601840124012, 0x901488220014, 0x500284018, 0x210c000e1, 0x410a08142, 0x28804202180],
  decodeTemplate true 0xc00a006019015003088804882841808444402401428224202201240e1 0x28404082410210110 [0x110a0044000f, 0x82308844420011, 0x601880124012, 0x901488220014, 0xc00284142018, 0x2105000e1, 0x410180240822, 0x28404],
  decodeTemplate true 0xc00a006019015083048804842881808484402401428224202201200e1 0x28024082410210110 [0x110a0042000f, 0x508880220011, 0x601848120012, 0x901288440014, 0xc003040e1018, 0x28210484142, 0x410180240822, 0x24082],
  decodeTemplate true 0xc08a006019015003048804842881808444402401428224202201280e1 0x48024082410210110 [0x11088044022000f, 0x82c08304011, 0x601844128012, 0x901288420014, 0xa00484142018, 0x2105000e1, 0x410180240822, 0x48024],
  decodeTemplate true 0xc00a006019015003008804882841828484402421448244222201280e1 0x208404802410210110 [0x110c0022000f, 0x284848422011, 0x601880128012, 0x901488242014, 0xa005000e1018, 0x210182440824, 0x208802410144, 0x404300],
  decodeTemplate true 0xc00a006019015003008804882841828484402421448244222281200e1 0x108404802410210110 [0x110a0044000f, 0xc00182228011, 0x601880144012, 0x488242120014, 0x901284422018, 0x1084048022100e1, 0x410300824, 0x500848],
  decodeTemplate true 0xc00a006019015003088804882841828484402421448244222201200e1 0x28404802410210110 [0x110c0022000f, 0x308440824011, 0x28601880144012, 0x901488242014, 0x284422018, 0x8022105000e1, 0x410182848, 0x404a00120],
  decodeTemplate true 0xc00a006019015083008804802841828484402421448244222281200e1 0x88404802410210110 [0x110a0048000f, 0x508242824011, 0x601880144012, 0x182440228014, 0x901284422018, 0x210c000e1, 0x410300848, 0x88404802120],
  decodeTemplate true 0xc00a006019015083008884802841828404402421448244222281200e1 0x48404802410210110 [0x110a0048000f, 0x508242824011, 0x601888144012, 0x182440228014, 0x901284422018, 0x210c000e1, 0x410300840, 0x48404802120],
  decodeTemplate true 0xc00a086019015083008804802841828404402421448244222201200e1 0x28404802410210110 [0x11048084022000f, 0x508242824011, 0x28601880144012, 0xa08182440014, 0xc003000e1018, 0x210901422, 0x802410284120, 0x404],
  decodeTemplate true 0xc08a006019015003008804802841828404402421448244222201280e1 0x48404802410210110 [0x110a0048000f, 0x284840422011, 0x601880128012, 0x500242014, 0x4048023000e1018, 0x210182440824, 0x48410901220, 0xc08144]
]

private def rows600 : List Template :=
[
  decodeTemplate true 0xc08a006019015003088804802841828404402421448244222201200e1 0x28404802410210110 [0x11088044022000f, 0x308840422011, 0x28601144012, 0x901480242014, 0x802500284018, 0x210c080e1, 0x410182824, 0x404a00120],
  decodeTemplate true 0xc00a006019015003008804882841828404442421488204222281240e1 0x108088404024802090050030 [0x3030088000f, 0x284148422011, 0xa005000e1012, 0xc00182228014, 0x901444018, 0x88802050601124, 0x108404090242820, 0x24488840],
  decodeTemplate true 0xc00a006019015003008804882841828404442421488284222201240e1 0x208804802410210110 [0x110c0022000f, 0x300444828011, 0x601880124012, 0x901488242014, 0x284840422018, 0x8022105000e1, 0x410a00148, 0x208804182],
  decodeTemplate true 0xc00a006019015003008804882841828484442421408204222281240e1 0x108804802410210110 [0x110a0000f, 0xc00182228011, 0x601848124012, 0x500880242014, 0x901284422018, 0x108210444820, 0x8024103000e1, 0x804488140],
  decodeTemplate true 0xc00a006019015003088804882841828404442421408284222201240e1 0x48804802410210110 [0x110a0000f, 0x802308444011, 0x48601880124012, 0x901488242014, 0x284840422018, 0x8042105000e1, 0x410182828, 0xc00140220],
  decodeTemplate true 0xc00a006019015003088804882841828484442421408204222201240e1 0x28804802410210110 [0x110c0022000f, 0x308880444011, 0x601848124012, 0x488242820014, 0x901284422018, 0x8022105000e1, 0x28410a00182, 0x804140],
  decodeTemplate true 0xc00a006019015003088884802841828404442421408204222201240e1 0x28804802410210110 [0x110c0022000f, 0x308444820011, 0x601888124012, 0x28901480242014, 0x284840422018, 0x8022105000e1, 0x410a00182, 0x804140],
  decodeTemplate true 0xc00a086019015003008804882841828404442421488204222201240e1 0x28804802410210110 [0x110c0022000f, 0xa08124011, 0x601880148012, 0x901488242014, 0x284840422018, 0x8022105000e1, 0x28804410300, 0x182444820],
  decodeTemplate true 0xc00a086019015083008804802841828404442421408204222201240e1 0x28804802410210110 [0x11048084022000f, 0x804508242011, 0x601880124012, 0xa08140422014, 0x182444820018, 0x210c000e1, 0x28410901284, 0x802300],
  decodeTemplate true 0xc00a006019015003088804882841828484442421408244222201200e1 0x28104802410210110 [0x110c0022000f, 0x308880444011, 0x601140824012, 0x488242120014, 0x901284422018, 0x8022105000e1, 0x28410a00182, 0x104848],
  decodeTemplate true 0xc00a006019015003088884802841828404442421408244222201200e1 0x28104802410210110 [0x110a0048000f, 0x802308444011, 0x601888120012, 0x28901242014, 0x284140422018, 0x104210c000e1, 0x410182824, 0x500840220],
  decodeTemplate true 0xc00a006019015083008804802841828484442421408244222281200e1 0x88104802410210110 [0x110a0048000f, 0x508242824011, 0x104601848012, 0xc00182228014, 0x901284422018, 0x210880444120, 0x8024103000e1, 0x88140]
]

private def rows612 : List Template :=
[
  decodeTemplate true 0xc00a006019015083008884802841828404442421408244222281200e1 0x48104802410210110 [0x110a0048000f, 0x508242824011, 0x104601840012, 0xc00140228014, 0x901284422018, 0x210888444120, 0x8024103000e1, 0x48182],
  decodeTemplate true 0xc00a086019015083008804802841828404442421408244222201200e1 0x28104802410210110 [0x11048084022000f, 0x508242824011, 0x601880120012, 0xa08140422014, 0x182444018, 0x104210c000e1, 0x28410901284, 0x802300],
  decodeTemplate true 0xc08a006019015003088804802841828404442421408244222201200e1 0x28104802410210110 [0x110a0048000f, 0x308880444011, 0x601840120012, 0x28901242014, 0x284140422018, 0x8022105000e1, 0x410182824, 0x104c08220],
  decodeTemplate true 0xc00a006019015003008804882841828444402421488284222201240e1 0x208404802410210110 [0x110c0022000f, 0x284148422011, 0x601880124012, 0x901488242014, 0xa005000e1018, 0x210182440828, 0x410300844, 0x208404802],
  decodeTemplate true 0xc00a006019015003088804802841828444482421408284222201240e1 0x88404802410210110 [0x110c0022000f, 0x308844422011, 0x601880124012, 0xa00182448014, 0x901480242018, 0x8022105000e1, 0x410284140828, 0x88404],
  decodeTemplate true 0xc00a006019015003088804882841828444402421408284222201240e1 0x48404802410210110 [0x110a0044000f, 0x308844422011, 0x48601880124012, 0x901488242014, 0xc00284140018, 0x8022105000e1, 0x410182828, 0x404220],
  decodeTemplate true 0xc00a006019015083008804802841828444402421408284222201240e1 0x48404802410210110 [0x110a0044000f, 0x508880242011, 0x48601124012, 0x901422014, 0xc003000e1018, 0x404210182828, 0x802410284140, 0x480844220],
  decodeTemplate true 0xc00a006019015083008884802841828444402421408204222281240e1 0x48404802410210110 [0x110a0048000f, 0x508242820011, 0x601888124012, 0x182440228014, 0x300844422018, 0x210c000e1, 0x48410901284, 0x404802140],
  decodeTemplate true 0xc00a086019015083008804802841828444402421408204222201240e1 0x28404802410210110 [0x110c0022000f, 0x508242820011, 0x601880124012, 0xa08182440014, 0x4048023000e1018, 0x210901422, 0x28410284140, 0x480844],
  decodeTemplate true 0xc08a006019015003008804802841828444402421488204222281240e1 0x88404802410210110 [0x110a0048000f, 0xc08242124011, 0x601148820012, 0x182440228014, 0x901284422018, 0x8022105000e1, 0x88410300844, 0x404880],
  decodeTemplate true 0xc08a006019015003088804802841828444402421408204222201240e1 0x28404802410210110 [0x110a0044000f, 0x404308820011, 0x601880124012, 0x28901480242014, 0x284140422018, 0x8022105000e1, 0x410182844220, 0xc08],
  decodeTemplate true 0xc00a006019015003088844802801828404482421448284222241200e1 0x88404802410210110 [0x110c0028000f, 0x308884422011, 0x601144828012, 0x901480242014, 0x500840224018, 0x210182448, 0x410a000e1, 0x88404802120]
]

private def rows624 : List Template :=
[
  decodeTemplate true 0xc00a006019015003088844882801828404402421448284222241200e1 0x48404802410210110 [0x110a0044000f, 0x308884422011, 0x601144828012, 0x901488242014, 0xc00182224018, 0x8022105000e1, 0x410280840120, 0x48404],
  decodeTemplate true 0xc00a006019015083008844802881828404402421448284222241200e1 0x48404802410210110 [0x110a0048000f, 0x508840224011, 0x601144828012, 0x901288422014, 0xc003000e1018, 0x210182440, 0x410884242120, 0x48404802],
  decodeTemplate true 0xc00a006019015083008844802881828484402421448204222241200e1 0x28404802410210110 [0x110a0044000f, 0x802508224011, 0x601144820012, 0x901288422014, 0xc003000e1018, 0x404210182848, 0x410884242120, 0x28480],
  decodeTemplate true 0xc00a086019015083008844802801828404402421448204222241200e1 0x28404802410210110 [0x110c0028000f, 0x508840224011, 0x601144820012, 0xa08182440014, 0x4048023000e1018, 0x210901422, 0x410884242120, 0x28480],
  decodeTemplate true 0xc08a006019015003008844802881828404402421448204222241280e1 0x48404802410210110 [0x110a0044000f, 0xc08182224011, 0x601144820012, 0x901288422014, 0x4048023000e1018, 0x48210500884, 0x410242128, 0x480840],
  decodeTemplate true 0xc08a006019015003088844802801828404402421448204222241200e1 0x28404802410210110 [0x110a0048000f, 0x308884422011, 0x601144820012, 0xc08242120014, 0x182440224018, 0x8022105000e1, 0x28410901280, 0x404840],
  decodeTemplate true 0xc00a006019015003088844882801828404442421408284222241200e1 0x48104802410210110 [0x110c0028000f, 0x308884422011, 0x601140828012, 0x901488242014, 0x500840224018, 0x1048022100e1, 0x48410a00182, 0x444120],
  decodeTemplate true 0xc00a006019015003088844882801828484442421408204222241200e1 0x28104802410210110 [0x11028082000f, 0x308884422011, 0x28601140012, 0x901488242014, 0x802500224018, 0x104210c000e1, 0x410182848, 0xa00444120],
  decodeTemplate true 0xc00a086019015083008844802801828404442421408204222241200e1 0x28104802410210110 [0x110c0028000f, 0x508840224011, 0x601884120012, 0x300422014, 0x182444820018, 0x1048022100e1, 0x28410901242, 0xa08480140],
  decodeTemplate true 0xc00a006019015083048804802801828484442421408244222281200e1 0x88084802410210110 [0x110c0028000f, 0x304848422011, 0x88601140824012, 0x508880242014, 0xa000e1018, 0x210182444, 0x84410901228, 0x802480120],
  decodeTemplate true 0xc00a006019015083048804802881828484442421408244222201200e1 0x28084802410210110 [0x110a0048000f, 0x304848422011, 0x601140824012, 0x508880242014, 0xc000e1018, 0x28210182444, 0x802410288120, 0x84901220],
  decodeTemplate true 0xc00a006019015083048884802801828404442421408244222281200e1 0x48084802410210110 [0x110c0028000f, 0x48802304480011, 0x601140824012, 0x508242014, 0xa000e1018, 0x210888444120, 0x410182840228, 0x84901422]
]

private def rows636 : List Template :=
[
  decodeTemplate true 0xc00a086019015003048804882801828404442421408244222201280e1 0x48084802410210110 [0x110c0022000f, 0x304488840011, 0x601880128012, 0xa08140422014, 0x84901242018, 0x210182444, 0x8024100e1, 0x48500280824],
  decodeTemplate true 0xc00a086019015003048804882801828404442421488244222201200e1 0x28084802410210110 [0x110c0028000f, 0x304488840011, 0x601148824012, 0xa08422014, 0x880242120018, 0x28210182444, 0x84410901220, 0x8025000e1],
  decodeTemplate true 0xc00a086019015083048804802801828404442421408244222201200e1 0x48084802410210110 [0x11048084022000f, 0x48304880422011, 0x601140824012, 0x508242014, 0x901280444018, 0x210c000e1, 0x410a08182, 0x84802120],
  decodeTemplate true 0xc08a006019015003048804802801828404442421488244222281200e1 0x88084802410210110 [0x110a0048000f, 0xc08304011, 0x84601148012, 0x182840228014, 0x901280422018, 0x8022105000e1, 0x88410242824, 0x880444120],
  decodeTemplate true 0xc08a006019015003048804802881828404442421408244222201280e1 0x48084802410210110 [0x110a0048000f, 0x304840422011, 0x601880128012, 0x901242014, 0x182444220018, 0x210c080e1, 0x410288140824, 0x48084802500],
  decodeTemplate true 0xc08a006019015003048804802881828404442421488244222201200e1 0x28084802410210110 [0x110a0048000f, 0x304880422011, 0x601148824012, 0x28901242014, 0x182444220018, 0x210c080e1, 0x410288840120, 0x84802500],
  decodeTemplate true 0xc00a086019015003048804882801828444402421408204222201280e1 0x48024802410210110 [0x110c0028000f, 0x304488820011, 0x601844128012, 0xa08140422014, 0x24901242018, 0x8022105000e1, 0x48410182220, 0x880440],
  decodeTemplate true 0xc00a086019015003048804882801828444402421488204222201200e1 0x28024802410210110 [0x110c0022000f, 0x304488820011, 0x24601880148012, 0xa08422014, 0x901242018, 0x8022105000e1, 0x28410182844, 0x280440120],
  decodeTemplate true 0xc00a006019015083048804842881828484402421408244222201200e1 0x28044802410210110 [0x110c0022000f, 0x304848422011, 0x601140824012, 0x508880242014, 0xa000e1018, 0x28210182440, 0x44410901288, 0x802484120],
  decodeTemplate true 0xc00a006019015083048884842801828404402421408244222281200e1 0x48044802410210110 [0x110a0044000f, 0x304888422011, 0x601140824012, 0x508242014, 0xc000e1018, 0x48210901484, 0x410182840228, 0x44802280120],
  decodeTemplate true 0xc00a086019015003048804842801828404402421488244222201200e1 0x28044802410210110 [0x110c0022000f, 0x304880422011, 0x601148824012, 0xa085000e1014, 0x901484242018, 0x28210182440, 0x410280840120, 0x44802],
  decodeTemplate true 0xc00a086019015003048804842801828404482421408244222201280e1 0x88044802410210110 [0x110c0028000f, 0x304880448011, 0x601840128012, 0xa08140422014, 0x901484242018, 0x8022105000e1, 0x410182824, 0x88044220]
]

private def rows648 : List Template :=
[
  decodeTemplate true 0xc00a086019015083048804842801828404402421408244222201200e1 0x48044802410210110 [0x11088044022000f, 0x304840422011, 0x601140824012, 0x508242014, 0x901484018, 0x210c000e1, 0x44410a08182, 0x48802280120],
  decodeTemplate true 0xc08a006019015003048804842801828404402421488244222281200e1 0x88044802410210110 [0x11088044000f, 0xc08304011, 0x601148824012, 0x182840228014, 0x44901280422018, 0x8022105000e1, 0x88410242120, 0xa00484],
  decodeTemplate true 0xc08a006019015003048804842881828404402421408244222201280e1 0x48044802410210110 [0x110a0044000f, 0xc08304011, 0x601840128012, 0x288140422014, 0x901484242018, 0x8022105000e1, 0x48410182824, 0x44880220],
  decodeTemplate true 0xc08a006019015003048804842881828404402421488244222201200e1 0x28044802410210110 [0x110a0044000f, 0xc08304011, 0x601148824012, 0x901288422014, 0x484242120018, 0x8022105000e1, 0x410182840220, 0x28044880],
  decodeTemplate true 0xc00a006019015083048804842881828444402421408284222201200e1 0x48024802410210110 [0x110c0022000f, 0x48304880422011, 0x601844120012, 0x508242014, 0xa000e1018, 0x210182440828, 0x24410901288, 0x802484140],
  decodeTemplate true 0xc00a006019015083048884842801828444402421408204222281200e1 0x48024802410210110 [0x110a0044000f, 0x304888422011, 0x601844120012, 0x508242820014, 0xc000e1018, 0x48210901484, 0x410182228, 0x24802280140],
  decodeTemplate true 0xc00a086019015003048804842801828444402421488204222201200e1 0x28024802410210110 [0x110c0022000f, 0x304880422011, 0x601148820012, 0xa085000e1014, 0x901484242018, 0x28210182844, 0x802410280120, 0x24440],
  decodeTemplate true 0xc00a086019015003048804842801828444482421408204222201280e1 0x88024802410210110 [0x110c0028000f, 0x304448820011, 0x601880128012, 0xa08140422014, 0x901484242018, 0x8022105000e1, 0x410182844220, 0x88024],
  decodeTemplate true 0xc00a086019015083048804842801828444402421408204222201200e1 0x28024802410210110 [0x11028044082000f, 0x304880422011, 0x601844120012, 0x508242014, 0x901484220018, 0x210c000e1, 0x24410a08182, 0x28802140],
  decodeTemplate true 0xc08a006019015003048804842801828444402421488204222281200e1 0x88024802410210110 [0x11028044082000f, 0xc08304011, 0x24601880148012, 0x182228014, 0x844422018, 0x8022105000e1, 0x88410901242, 0xa00484120],
  decodeTemplate true 0xc08a006019015003048804842881828444402421408204222201280e1 0x48024802410210110 [0x11088044022000f, 0xc08304011, 0x601844128012, 0x288140422014, 0x901484242018, 0x8022105000e1, 0x48024410a00182, 0x820],
  decodeTemplate true 0xc08a006019015003048804842881828444402421488204222201200e1 0x28024802410210110 [0x11088044022000f, 0xc08304011, 0x601148820012, 0x901288422014, 0x484242120018, 0x8022105000e1, 0x28410182844, 0x24a00]
]

private def rows660 : List Template :=
[
  decodeTemplate true 0xc00a086019015003048844802801828404482421408204222201280e1 0x88024802410210110 [0x110c0028000f, 0x304448820011, 0x601884128012, 0xa08140422014, 0x24901480242018, 0x8022105000e1, 0x410182840220, 0x88],
  decodeTemplate true 0xc00a086019015003048844882801828404442421408204222201280e1 0x48024802410210110 [0x110c0022000f, 0x304488840011, 0x601884128012, 0xa08140422014, 0x24901242018, 0x210182444820, 0x8024100e1, 0x48500280],
  decodeTemplate true 0xc00a086019015003048844882801828404442421488204222201200e1 0x28024802410210110 [0x110c0022000f, 0x304488820011, 0x601884148012, 0xa08422014, 0x24901242018, 0x28210182444, 0x410280840120, 0x8025000e1],
  decodeTemplate true 0xc00a086019015083048844802801828404442421408204222201200e1 0x28024802410210110 [0x11048084022000f, 0x304422011, 0x601884120012, 0x508242820014, 0x901280444018, 0x210c000e1, 0x24410a08182, 0x28802140],
  decodeTemplate true 0xc08a006019015003048844802801828404442421488204222281200e1 0x88024802410210110 [0x110a0048000f, 0xc08304011, 0x24601148012, 0x182840228014, 0x901280422018, 0x8022105000e1, 0x410884242120, 0x88444820],
  decodeTemplate true 0xc08a006019015003048844802881828404442421408204222201280e1 0x48024802410210110 [0x110a0048000f, 0x304840422011, 0x601884128012, 0x901242014, 0x182444220018, 0x210c080e1, 0x410288140820, 0x48024802500],
  decodeTemplate true 0xc08a006019015003048844802881828404442421488204222201200e1 0x28024802410210110 [0x11048084022000f, 0x304422011, 0x601884148012, 0x28901242014, 0x182444820018, 0x210c080e1, 0x802410288120, 0x24a00500],
  decodeTemplate true 0xc08a046019015003008804802881828404442421408204222201280e1 0x48024802410210110 [0x11048084022000f, 0x24c08242011, 0x601880128012, 0x901288422014, 0xa045000e1018, 0x210182444820, 0x48802410300, 0x140],
  decodeTemplate true 0xc08a046019015003008804802801828404442421488204222281240e1 0x88084802410210110 [0x11028082000f, 0xa04480148011, 0x88601840124012, 0xc08242014, 0x300880422018, 0x8022105000e1, 0x84410901228, 0x182444],
  decodeTemplate true 0xc08a046019015003008804802881828404442421488204222201240e1 0x28084802410210110 [0x11048084022000f, 0xa04148422011, 0x601880124012, 0xc08242014, 0x8023000e1018, 0x210182444820, 0x410901288, 0x28084500],
  decodeTemplate true 0xc08a046019015003088804802801828404442421408204222201240e1 0x28084802410210110 [0x11028082000f, 0x308880444011, 0x601840124012, 0x28901480242014, 0xa04140422018, 0x8022105000e1, 0x410182220, 0x84c08],
  decodeTemplate true 0xc08a046019015003008804842881828404402421488204222201240e1 0x28044802410210110 [0x11088044022000f, 0xa04148422011, 0x601840124012, 0xc08242014, 0x300484820018, 0x8022105000e1, 0x44410901288, 0x28182]
]

private def rows672 : List Template :=
[
  decodeTemplate true 0xc08a046019015003088804842801828404402421408204222201240e1 0x28044802410210110 [0x11028044082000f, 0x308484840011, 0x601880124012, 0x28901242014, 0xa04140422018, 0x8022105000e1, 0x44410182220, 0xc08],
  decodeTemplate true 0xc08a046019015003008804842881828404402421448204222201280e1 0x48024802410210110 [0x11088044022000f, 0x48a04182011, 0x601144820012, 0xc08242014, 0x300840422018, 0x8022105000e1, 0x24410901288, 0x484128],
  decodeTemplate true 0xc08a046019015003088804842801828404402421448204222201200e1 0x28024802410210110 [0x11088044022000f, 0x308484840011, 0x601144820012, 0x28901242014, 0xa04422018, 0x8022105000e1, 0x24410182, 0xc08280120],
  decodeTemplate true 0xc08a046019015043088804802801828404402421408204222201200e1 0x28024802410210110 [0x11088044022000f, 0x308840422011, 0x601140820012, 0x28901480242014, 0x8025040e1018, 0x24210c08182, 0x410a04120, 0x280],
  decodeTemplate true 0xc00a086019015043028804802801808444422401488224282241200e1 0x88084082410210110 [0x110c0028000f, 0x82a08504011, 0x88601844120012, 0x302880428014, 0x180442224018, 0x2100e1, 0x84410148822, 0x901480240],
  decodeTemplate true 0xc00a086019015043028804802801888444422401408224282241200e1 0x48084082410210110 [0x11048024000f, 0x82a08504011, 0x601188844012, 0x302880428014, 0x901442224018, 0x210c000e1, 0x410280140822, 0x48084120],
  decodeTemplate true 0xc00a086019015043028804882801808444422401408224202241280e1 0x48084082410210110 [0x11088024042000f, 0x82a08504011, 0x84601140012, 0x302488014, 0x901442224018, 0x210c000e1, 0x48410180822, 0x280844128],
  decodeTemplate true 0xc00a086019015043028804882801808444422401488224202241200e1 0x28084082410210110 [0x11088024042000f, 0x82a08504011, 0x28601180844012, 0x302488014, 0x901442224018, 0x210c000e1, 0x410280148822, 0x84120],
  decodeTemplate true 0xc00a086019015043028804802841888444422401408224282201200e1 0x48024082410210110 [0x11048024000f, 0x82a08504011, 0x48601880120012, 0x302428014, 0x24901442018, 0x210c000e1, 0x410284140822, 0x188844220],
  decodeTemplate true 0xc00a086019015043028804882841808444422401408224202201280e1 0x48024082410210110 [0x11088024042000f, 0x82a08504011, 0x601844128012, 0xc003020e1014, 0x901284442018, 0x210488140822, 0x48410180220, 0x24],
  decodeTemplate true 0xc00a086019015043028804882841808444422401488224202201200e1 0x28024082410210110 [0x11088024042000f, 0x82a08504011, 0x24601148012, 0xc003020e1014, 0x284442120018, 0x210488822, 0x410901220, 0x28180844],
  decodeTemplate true 0xc08a006019015043028804802841808444422401488224202281200e1 0x88024082410210110 [0x110a0042000f, 0x504880228011, 0x88601844120012, 0xc083020e1014, 0x901284442018, 0x210480148822, 0x24410180240, 0x82]
]

private def rows684 : List Template :=
[
  decodeTemplate true 0xc08a006019015043028804802841888444422401408224202281200e1 0x48024082410210110 [0x110a0042000f, 0x504880228011, 0x601188844012, 0xc083020e1014, 0x901284442018, 0x210480140822, 0x82410240120, 0x48024],
  decodeTemplate true 0xc00a086019015043028844882801808404422441408224202201280e1 0x48024082410210110 [0x110c0022000f, 0x48504280822011, 0x601884140012, 0x302488840014, 0x82901244420018, 0x210442128, 0x410a080e1, 0x24180],
  decodeTemplate true 0xc08a046019015043028804802801808404422401488224202281200e1 0x88024082410210110 [0x11028084042000f, 0x82504228011, 0x24601880148012, 0xc083020e1014, 0xa04442120018, 0x210901480, 0x410180240822, 0x88],
  decodeTemplate true 0xc08a046019015043028804802801808404422481408224202201280e1 0x88024082410210110 [0x11048084022000f, 0x504248822011, 0x601880128012, 0xc083020e1014, 0xa04180442018, 0x82210901420, 0x24410280140, 0x88],
  decodeTemplate true 0xc08a046019015043028804802801888404422401408224202281200e1 0x48024082410210110 [0x11088024042000f, 0x82504840228011, 0x24601188012, 0xc083020e1014, 0xa04442120018, 0x48210901480, 0x410280140822, 0x0],
  decodeTemplate true 0xc08a046019015043028804802801888404422481408224202201200e1 0x28024082410210110 [0x11048084022000f, 0x504248822011, 0x24601188012, 0xc083020e1014, 0xa04442120018, 0x82210901420, 0x28410280140, 0x880]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows0_checked : rows0.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows12_checked : rows12.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows24_checked : rows24.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows36_checked : rows36.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows48_checked : rows48.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows60_checked : rows60.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows72_checked : rows72.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows84_checked : rows84.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows96_checked : rows96.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows108_checked : rows108.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows120_checked : rows120.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows132_checked : rows132.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows144_checked : rows144.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows156_checked : rows156.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows168_checked : rows168.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows180_checked : rows180.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows192_checked : rows192.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows204_checked : rows204.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows216_checked : rows216.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows228_checked : rows228.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows240_checked : rows240.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows252_checked : rows252.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows264_checked : rows264.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows276_checked : rows276.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows288_checked : rows288.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows300_checked : rows300.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows312_checked : rows312.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows324_checked : rows324.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows336_checked : rows336.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows348_checked : rows348.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows360_checked : rows360.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows372_checked : rows372.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows384_checked : rows384.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows396_checked : rows396.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows408_checked : rows408.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows420_checked : rows420.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows432_checked : rows432.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows444_checked : rows444.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows456_checked : rows456.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows468_checked : rows468.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows480_checked : rows480.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows492_checked : rows492.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows504_checked : rows504.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows516_checked : rows516.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows528_checked : rows528.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows540_checked : rows540.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows552_checked : rows552.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows564_checked : rows564.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows576_checked : rows576.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows588_checked : rows588.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows600_checked : rows600.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows612_checked : rows612.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows624_checked : rows624.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows636_checked : rows636.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows648_checked : rows648.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows660_checked : rows660.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows672_checked : rows672.all fastTemplate = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows684_checked : rows684.all fastTemplate = true := by decide +kernel

private def templates : List Template :=
  rows0 ++
  rows12 ++
  rows24 ++
  rows36 ++
  rows48 ++
  rows60 ++
  rows72 ++
  rows84 ++
  rows96 ++
  rows108 ++
  rows120 ++
  rows132 ++
  rows144 ++
  rows156 ++
  rows168 ++
  rows180 ++
  rows192 ++
  rows204 ++
  rows216 ++
  rows228 ++
  rows240 ++
  rows252 ++
  rows264 ++
  rows276 ++
  rows288 ++
  rows300 ++
  rows312 ++
  rows324 ++
  rows336 ++
  rows348 ++
  rows360 ++
  rows372 ++
  rows384 ++
  rows396 ++
  rows408 ++
  rows420 ++
  rows432 ++
  rows444 ++
  rows456 ++
  rows468 ++
  rows480 ++
  rows492 ++
  rows504 ++
  rows516 ++
  rows528 ++
  rows540 ++
  rows552 ++
  rows564 ++
  rows576 ++
  rows588 ++
  rows600 ++
  rows612 ++
  rows624 ++
  rows636 ++
  rows648 ++
  rows660 ++
  rows672 ++
  rows684
private theorem all_join {α : Type} {f : α → Bool} {xs ys : List α}
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true :=
  List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨hx,hy⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem templates_fast : templates.all fastTemplate = true :=
  all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join rows0_checked rows12_checked) rows24_checked) rows36_checked) rows48_checked) rows60_checked) rows72_checked) rows84_checked) rows96_checked) rows108_checked) rows120_checked) rows132_checked) rows144_checked) rows156_checked) rows168_checked) rows180_checked) rows192_checked) rows204_checked) rows216_checked) rows228_checked) rows240_checked) rows252_checked) rows264_checked) rows276_checked) rows288_checked) rows300_checked) rows312_checked) rows324_checked) rows336_checked) rows348_checked) rows360_checked) rows372_checked) rows384_checked) rows396_checked) rows408_checked) rows420_checked) rows432_checked) rows444_checked) rows456_checked) rows468_checked) rows480_checked) rows492_checked) rows504_checked) rows516_checked) rows528_checked) rows540_checked) rows552_checked) rows564_checked) rows576_checked) rows588_checked) rows600_checked) rows612_checked) rows624_checked) rows636_checked) rows648_checked) rows660_checked) rows672_checked) rows684_checked

private theorem templates_checked : templates.all checkTemplate = true :=
  List.all_eq_true.mpr fun r hr => fastTemplate_sound (List.all_eq_true.mp templates_fast r hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_0 : fastFirst false 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_1 : fastFirst false 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_6 : fastFirst false 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_26 : fastFirst false 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_73 : fastFirst false 73 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_74 : fastFirst false 74 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_77 : fastFirst false 77 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_0_125 : fastFirst false 125 = true := by decide +kernel

private theorem roots_0 : firstCols false = [0, 1, 6, 26, 73, 74, 77, 125] := by decide +kernel

private theorem all_first_0 : (firstCols false).all (fastFirst false) = true := by
  rw [roots_0]
  exact by
    simp only [List.all_cons,Bool.and_eq_true,List.all_nil]
    exact ⟨audit_0_0, ⟨audit_0_1, ⟨audit_0_6, ⟨audit_0_26, ⟨audit_0_73, ⟨audit_0_74, ⟨audit_0_77, ⟨audit_0_125, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_1_0 : fastFirst true 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_1_73 : fastFirst true 73 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem audit_1_125 : fastFirst true 125 = true := by decide +kernel

private theorem roots_1 : firstCols true = [0, 73, 125] := by decide +kernel

private theorem all_first_1 : (firstCols true).all (fastFirst true) = true := by
  rw [roots_1]
  exact by
    simp only [List.all_cons,Bool.and_eq_true,List.all_nil]
    exact ⟨audit_1_0, ⟨audit_1_73, ⟨audit_1_125, True.intro⟩⟩⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes0 : routeRows0.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes24 : routeRows24.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes48 : routeRows48.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes72 : routeRows72.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes96 : routeRows96.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes120 : routeRows120.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes144 : routeRows144.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes168 : routeRows168.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes192 : routeRows192.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes216 : routeRows216.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes240 : routeRows240.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes264 : routeRows264.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes288 : routeRows288.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes312 : routeRows312.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes336 : routeRows336.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes360 : routeRows360.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes384 : routeRows384.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes408 : routeRows408.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes432 : routeRows432.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes456 : routeRows456.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes480 : routeRows480.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes504 : routeRows504.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes528 : routeRows528.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes552 : routeRows552.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes576 : routeRows576.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes600 : routeRows600.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes624 : routeRows624.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes648 : routeRows648.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes672 : routeRows672.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes696 : routeRows696.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes720 : routeRows720.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes744 : routeRows744.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes768 : routeRows768.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes792 : routeRows792.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes816 : routeRows816.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes840 : routeRows840.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes864 : routeRows864.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes888 : routeRows888.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes912 : routeRows912.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes936 : routeRows936.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes960 : routeRows960.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes984 : routeRows984.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1008 : routeRows1008.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1032 : routeRows1032.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1056 : routeRows1056.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1080 : routeRows1080.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1104 : routeRows1104.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1128 : routeRows1128.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1152 : routeRows1152.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1176 : routeRows1176.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1200 : routeRows1200.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1224 : routeRows1224.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1248 : routeRows1248.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1272 : routeRows1272.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1296 : routeRows1296.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1320 : routeRows1320.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1344 : routeRows1344.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1368 : routeRows1368.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1392 : routeRows1392.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_routes1416 : routeRows1416.all (checkRouting templates) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem routes_checked : ∀ s ∈ routes, checkRoute templates s = true :=
  fun s hs => checkRouting_sound hs (List.all_eq_true.mp (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join (all_join checked_routes0 checked_routes24) checked_routes48) checked_routes72) checked_routes96) checked_routes120) checked_routes144) checked_routes168) checked_routes192) checked_routes216) checked_routes240) checked_routes264) checked_routes288) checked_routes312) checked_routes336) checked_routes360) checked_routes384) checked_routes408) checked_routes432) checked_routes456) checked_routes480) checked_routes504) checked_routes528) checked_routes552) checked_routes576) checked_routes600) checked_routes624) checked_routes648) checked_routes672) checked_routes696) checked_routes720) checked_routes744) checked_routes768) checked_routes792) checked_routes816) checked_routes840) checked_routes864) checked_routes888) checked_routes912) checked_routes936) checked_routes960) checked_routes984) checked_routes1008) checked_routes1032) checked_routes1056) checked_routes1080) checked_routes1104) checked_routes1128) checked_routes1152) checked_routes1176) checked_routes1200) checked_routes1224) checked_routes1248) checked_routes1272) checked_routes1296) checked_routes1320) checked_routes1344) checked_routes1368) checked_routes1392) checked_routes1416) s hs)

private def movedBits (p : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun j z => 2 ^ edgeImageIndex p j ||| z) 0

private theorem movedBits_spec (p j : Nat) (xs : List Nat) :
    (movedBits p xs).testBit j = true ↔ ∃ k ∈ xs, edgeImageIndex p k = j := by
  induction xs with
  | nil => simp [movedBits]
  | cons x xs ih =>
    simp only [movedBits,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq]
    change (edgeImageIndex p x = j ∨ (movedBits p xs).testBit j = true) ↔
      ∃ k ∈ x :: xs, edgeImageIndex p k = j
    rw [ih]
    constructor
    · rintro (h | ⟨k,hk,he⟩)
      · exact ⟨x,List.mem_cons_self,h⟩
      · exact ⟨k,List.mem_cons_of_mem _ hk,he⟩
    · rintro ⟨k,hk,he⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl he
      · exact Or.inr ⟨k,hk,he⟩

private theorem edgeImage_inj {p j k : Nat} (hp : p < 144) (hj : j < 18) (hk : k < 18)
    (h : edgeImageIndex p j = edgeImageIndex p k) : j = k := by
  let xs := (List.range 18).map (edgeImageIndex p)
  have hdata : (List.range 144).all (fun q =>
      decide (((List.range 18).map (edgeImageIndex q)).Nodup)) = true := by decide +kernel
  have hn : xs.Nodup := of_decide_eq_true (List.all_eq_true.mp hdata p (List.mem_range.mpr hp))
  have hj' : j < xs.length := by simpa [xs] using hj
  have hk' : k < xs.length := by simpa [xs] using hk
  have hjv : xs[j] = edgeImageIndex p j := by simp [xs]
  have hkv : xs[k] = edgeImageIndex p k := by simp [xs]
  have heq := (hjv.trans h).trans hkv.symm
  exact (hn.idxOf_getElem j hj').symm.trans
    ((congrArg (fun n => xs.idxOf n) heq).trans (hn.idxOf_getElem k hk'))

private def imageFast (c p : Nat) : Bool :=
  if p < 144 then
    let cp := imageAt c p
    cp < orbitBytes.length && wordAt cp == movedBits p (wordAt c).bitIndices
  else imageCheck c p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem imageFast_sound {c p : Nat} (h : imageFast c p = true) : imageCheck c p = true := by
  by_cases hp : p < 144
  · simp only [imageFast,if_pos hp,Bool.and_eq_true] at h
    unfold imageCheck
    rw [Bool.and_eq_true]
    refine ⟨h.1,List.all_eq_true.mpr ?_⟩
    intro j hj
    have hj' := List.mem_range.mp hj
    apply beq_iff_eq.mpr
    rw [beq_iff_eq.mp h.2]
    apply Bool.eq_iff_iff.mpr
    rw [movedBits_spec]
    constructor
    · intro hx
      exact ⟨j,Nat.mem_bitIndices.mpr hx,rfl⟩
    · rintro ⟨k,hk,he⟩
      have hbit : (wordAt c).testBit k = true := Nat.mem_bitIndices.mp hk
      have hk' : k < 18 := by
        by_contra! hge
        have hbound : wordAt c < 2^18 :=
          (show wordAt c ≤ 262143 from Nat.and_le_right).trans_lt (by decide)
        have hpow : (2 : Nat)^18 ≤ 2^k := Nat.pow_le_pow_right (by decide) hge
        have hfalse := Nat.testBit_lt_two_pow (hbound.trans_le hpow)
        exact Bool.noConfusion (hfalse.symm.trans hbit)
      rwa [← edgeImage_inj hp hk' hj' he]
  · simpa only [imageFast,if_neg hp] using h

private def imgChunk (start n : Nat) : Bool :=
  (List.range' start n).all (fun p => (List.range orbitBytes.length).all (fun c => imageFast c p))

private theorem imgChunk_sound {start n : Nat} (h : imgChunk start n = true) :
    ∀ p, start ≤ p → p < start+n → ∀ c < orbitBytes.length, imageCheck c p = true :=
  fun p h₁ h₂ c hc => imageFast_sound (List.all_eq_true.mp
    (List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨h₁,h₂⟩)) c (List.mem_range.mpr hc))

private theorem imgChunk_join {start m n : Nat}
    (h₁ : ∀ p, start ≤ p → p < start+m → ∀ c < orbitBytes.length, imageCheck c p = true)
    (h₂ : ∀ p, start+m ≤ p → p < start+m+n → ∀ c < orbitBytes.length, imageCheck c p = true) :
    ∀ p, start ≤ p → p < start+(m+n) → ∀ c < orbitBytes.length, imageCheck c p = true := by
  intro p hp hp' c hc
  by_cases h : p < start+m
  · exact h₁ p hp h c hc
  · exact h₂ p (by omega) (by omega) c hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_0_2 : imgChunk 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_2_4 : imgChunk 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_4_6 : imgChunk 4 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_6_9 : imgChunk 6 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_9_11 : imgChunk 9 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_11_13 : imgChunk 11 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_13_15 : imgChunk 13 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_15_18 : imgChunk 15 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_18_20 : imgChunk 18 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_20_22 : imgChunk 20 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_22_24 : imgChunk 22 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_24_27 : imgChunk 24 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_27_29 : imgChunk 27 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_29_31 : imgChunk 29 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_31_33 : imgChunk 31 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_33_36 : imgChunk 33 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_36_38 : imgChunk 36 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_38_40 : imgChunk 38 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_40_42 : imgChunk 40 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_42_45 : imgChunk 42 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_45_47 : imgChunk 45 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_47_49 : imgChunk 47 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_49_51 : imgChunk 49 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_51_54 : imgChunk 51 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_54_56 : imgChunk 54 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_56_58 : imgChunk 56 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_58_60 : imgChunk 58 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_60_63 : imgChunk 60 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_63_65 : imgChunk 63 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_65_67 : imgChunk 65 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_67_69 : imgChunk 67 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_69_72 : imgChunk 69 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_72_74 : imgChunk 72 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_74_76 : imgChunk 74 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_76_78 : imgChunk 76 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_78_81 : imgChunk 78 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_81_83 : imgChunk 81 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_83_85 : imgChunk 83 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_85_87 : imgChunk 85 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_87_90 : imgChunk 87 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_90_92 : imgChunk 90 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_92_94 : imgChunk 92 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_94_96 : imgChunk 94 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_96_99 : imgChunk 96 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_99_101 : imgChunk 99 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_101_103 : imgChunk 101 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_103_105 : imgChunk 103 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_105_108 : imgChunk 105 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_108_110 : imgChunk 108 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_110_112 : imgChunk 110 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_112_114 : imgChunk 112 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_114_117 : imgChunk 114 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_117_119 : imgChunk 117 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_119_121 : imgChunk 119 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_121_123 : imgChunk 121 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_123_126 : imgChunk 123 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_126_128 : imgChunk 126 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_128_130 : imgChunk 128 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_130_132 : imgChunk 130 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_132_135 : imgChunk 132 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_135_137 : imgChunk 135 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_137_139 : imgChunk 137 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_139_141 : imgChunk 139 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem img_141_144 : imgChunk 141 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem images_checked : ∀ p < 144, ∀ c < orbitBytes.length, imageCheck c p = true :=
  fun p hp => (imgChunk_join (m := 72) (n := 72) (imgChunk_join (m := 36) (n := 36) (imgChunk_join (m := 18) (n := 18) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_0_2) (imgChunk_sound img_2_4)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_4_6) (imgChunk_sound img_6_9))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_9_11) (imgChunk_sound img_11_13)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_13_15) (imgChunk_sound img_15_18)))) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_18_20) (imgChunk_sound img_20_22)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_22_24) (imgChunk_sound img_24_27))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_27_29) (imgChunk_sound img_29_31)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_31_33) (imgChunk_sound img_33_36))))) (imgChunk_join (m := 18) (n := 18) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_36_38) (imgChunk_sound img_38_40)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_40_42) (imgChunk_sound img_42_45))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_45_47) (imgChunk_sound img_47_49)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_49_51) (imgChunk_sound img_51_54)))) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_54_56) (imgChunk_sound img_56_58)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_58_60) (imgChunk_sound img_60_63))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_63_65) (imgChunk_sound img_65_67)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_67_69) (imgChunk_sound img_69_72)))))) (imgChunk_join (m := 36) (n := 36) (imgChunk_join (m := 18) (n := 18) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_72_74) (imgChunk_sound img_74_76)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_76_78) (imgChunk_sound img_78_81))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_81_83) (imgChunk_sound img_83_85)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_85_87) (imgChunk_sound img_87_90)))) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_90_92) (imgChunk_sound img_92_94)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_94_96) (imgChunk_sound img_96_99))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_99_101) (imgChunk_sound img_101_103)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_103_105) (imgChunk_sound img_105_108))))) (imgChunk_join (m := 18) (n := 18) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_108_110) (imgChunk_sound img_110_112)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_112_114) (imgChunk_sound img_114_117))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_117_119) (imgChunk_sound img_119_121)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_121_123) (imgChunk_sound img_123_126)))) (imgChunk_join (m := 9) (n := 9) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_126_128) (imgChunk_sound img_128_130)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_130_132) (imgChunk_sound img_132_135))) (imgChunk_join (m := 4) (n := 5) (imgChunk_join (m := 2) (n := 2) (imgChunk_sound img_135_137) (imgChunk_sound img_137_139)) (imgChunk_join (m := 2) (n := 3) (imgChunk_sound img_139_141) (imgChunk_sound img_141_144))))))) p (Nat.zero_le _) hp


private theorem first_checked (t : Bool) : (firstCols t).all (fastFirst t) = true := by
  cases t
  · exact all_first_0
  · exact all_first_1


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem target_bridge (h : ColorRange 19 19) : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro i hlo hhi a hv
  have hv' : Valid (innerLines i a) := by
    with_unfolding_all exact hv
  obtain ⟨cs,hc⟩ := h i hlo hhi a hv'
  refine ⟨cs,?_⟩
  apply Eq.trans _ hc
  conv_lhs => whnf
  conv_rhs => whnf
  congr 1
  congr 1
  congr 1
  congr 1
  funext ms
  generalize (0 : Nat) = acc
  induction ms generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    conv_lhs => whnf
    conv_rhs => whnf
    rw [ih]

end E19OneTriple

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 :=
  E19OneTriple.target_bridge (E19OneTriple.finish E19OneTriple.templates E19OneTriple.templates_checked
    E19OneTriple.routes_checked E19OneTriple.images_checked E19OneTriple.first_checked)
