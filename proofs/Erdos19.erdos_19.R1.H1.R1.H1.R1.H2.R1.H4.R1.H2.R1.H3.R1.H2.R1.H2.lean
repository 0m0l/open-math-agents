import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
The three-to-seven-triple profiles have direct eight-color certificates. A row
records the mutually disjoint outer lines attached to one frame point.
-/
namespace E19ThreeToSevenTriples
open Finset

open private Point Block Blocks frame outer cone base cross
  crossPairs Fits Proper encode12 decode12 count12 testBit_encode12_nat testBit_encode12
  decode12_encode12 encode12_injective encode12_decode12 encode12_inter count12_encode12 encode12_eq_zero inter12_nonzero_iff encode12_pair
  stateOf12 stance respects frame_iff outer_iff cone_iff respects_frame respects_outer
  respects_cone pos checkPerm perm_of_check moveMask moveMask_bits moveMask_decode frame_mask
  pairMasks outerPairs crossMasks freePair state_cons map_twice pairwiseDisjoint disjoint_of_check
  Row missing checkColors mask_free cross_mem mem_pairMasks cross_mask pair_encode_inj_on
  verifyFits color_sound base_covered color_result mem_map_equiv cross_transport base_transport pullback
  profiles outerLines attachFrame innerLines SpaceValid Valid valid_masks ColorRange
  Row.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

private theorem affected_valid {e : Point ≃ Point} (he : respects e)
    (xs ys : List Nat) (hh : stateOf12 ys = (stateOf12 xs).image (map e.toEmbedding))
    (h : SpaceValid xs) : SpaceValid ys := by
  obtain ⟨hs,hl,hn,hmax,hcov,hcost⟩ := h
  unfold SpaceValid at *
  dsimp only
  rw [hh]
  have hfil : ((stateOf12 xs).image (map e.toEmbedding)).filter (fun a => 3 ≤ a.card) =
        ((stateOf12 xs).filter (fun a => 3 ≤ a.card)).image (map e.toEmbedding) := by
      ext a
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨b,hb,rfl⟩,hc⟩
        exact ⟨b,⟨hb,card_map _ ▸ hc⟩,rfl⟩
      · rintro ⟨b,⟨hb,hc⟩,rfl⟩
        exact ⟨⟨b,hb,rfl⟩,by simpa using hc⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [card_map]
    exact hs _ hB
  · intro A hA B hB hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    rw [← map_inter,card_map]
    exact hl _ hU _ hV (fun eq => hne (congrArg _ eq))
  · rwa [hfil,card_image_of_injective _ (map_injective _)]
  · rwa [hfil,card_image_of_injective _ (map_injective _)]
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨a,ha,hc,hy⟩ := hcov y ((respects_outer he y).mp hx)
    exact ⟨a.map e.toEmbedding,mem_image_of_mem _ ha,by simpa using hc,
      mem_map_equiv.mpr hy⟩
  · rw [sum_image (fun _ _ _ _ h => map_injective _ h)]
    simpa using hcost

private theorem space_of_valid {bs : List Nat} (hb : ∀ m ∈ bs, m < 4096)
    (h : Valid bs) : SpaceValid bs := by
  let M := bs.toFinset
  have hc (m : Nat) (hm : m ∈ M) : (decode12 m).card = count12 m := by
    rw [← count12_encode12, encode12_decode12 (hb _ (List.mem_toFinset.mp hm))]
  have hinj : Set.InjOn decode12 (↑M : Set Nat) := by
    intro a ha b hb' e
    have H := congrArg encode12 e
    rwa [encode12_decode12 (hb _ (List.mem_toFinset.mp ha)),
      encode12_decode12 (hb _ (List.mem_toFinset.mp hb'))] at H
  let big := M.filter (fun m => 3 ≤ count12 m)
  have hbig : big.image decode12 = (stateOf12 bs).filter (fun a => 3 ≤ a.card) := by
    ext A
    simp only [big, stateOf12, mem_image, mem_filter]
    constructor
    · rintro ⟨a,⟨ha,h3⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hc a ha ▸ h3⟩
    · rintro ⟨⟨a,ha,rfl⟩,h3⟩
      exact ⟨a,⟨ha,hc a ha ▸ h3⟩,rfl⟩
  have hcard : ((stateOf12 bs).filter fun a => 3 ≤ a.card).card = big.card := by
    rw [← hbig, card_image_of_injOn (hinj.mono fun _ hm => (mem_filter.mp hm).1)]
  obtain ⟨hs,hl,hn,hmax,hcov,hcost⟩ := h
  refine ⟨?_,?_,by rwa [hcard],by rwa [hcard],?_,?_⟩
  · intro A hA
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
    simpa only [hc m hm] using hs m hm
  · intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hB
    rw [← count12_encode12, encode12_inter, encode12_decode12 (hb _ (List.mem_toFinset.mp ha)),
      encode12_decode12 (hb _ (List.mem_toFinset.mp hb'))]
    exact hl a ha b hb' (fun e => hne (congrArg decode12 e))
  · intro x hx
    have hx5 : 5 ≤ x.val := (mem_filter.mp hx).2
    obtain ⟨m,hm,ht⟩ := hcov x.val (List.mem_toFinset.mpr (List.mem_range'_1.mpr
      ⟨hx5, by have := x.isLt; omega⟩))
    obtain ⟨hm',h3⟩ := mem_filter.mp hm
    exact ⟨decode12 m,mem_image_of_mem _ hm',hc m hm' ▸ h3,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  · change (∑ a ∈ M.image decode12, (a.card.choose 2 - 1)) ≤ 25
    rw [sum_image (fun _ ha _ hb' e => hinj ha hb' e)]
    have hsum : (∑ m ∈ M, ((decode12 m).card.choose 2 - 1)) =
        ∑ m ∈ M, ((count12 m).choose 2 - 1) := sum_congr rfl fun m hm => by rw [hc m hm]
    rwa [hsum]

private theorem crossMasks_shape :
    ∀ m ∈ crossMasks, ∃ x y : Point, x ∉ outer ∧ y ∈ outer ∧ m = encode12 {x,y} := by
  have h : crossMasks.all (fun m => (List.finRange 12).any (fun x =>
      (List.finRange 12).any (fun y => x.val < 5 && 5 ≤ y.val && m == encode12 {x,y}))) = true := by
    decide +kernel
  intro m hm
  simpa [List.any_eq_true, outer, and_assoc] using List.all_eq_true.mp h m hm

private theorem crossMasks_nodup : crossMasks.Nodup := by decide +kernel

private theorem disjoint_check (ms : List Nat) (acc : Nat)
    (ha : ∀ m ∈ ms, m &&& acc = 0)
    (hp : ms.Pairwise (fun a b => a &&& b = 0)) : pairwiseDisjoint ms acc = true := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp hp
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq]
    refine ⟨ha _ (by simp), ih _ (fun n hn => ?_) ht⟩
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.and_comm n m]
    exact ⟨hs _ hn, ha _ (List.mem_cons_of_mem _ hn)⟩

private theorem result_color (bs : List Nat) (hb : ∀ m ∈ bs, m < 4096)
    (h : ∃ R, R ⊆ cross (stateOf12 bs) ∧ Fits (cross (stateOf12 bs) \ R) 4 ∧
      ∃ c : ↑(base ∪ stateOf12 bs ∪ crossPairs R) → Fin 8, Proper c) :
    ∃ colors, checkColors bs colors = true := by
  classical
  obtain ⟨R,hR,hfit,c,hc⟩ := h
  let S := base ∪ stateOf12 bs ∪ crossPairs R
  let cls (i : Fin 8) := (S.attach.toList.filter (fun a => c a == i))
  let colors : List (List Nat) := List.ofFn fun i => (cls i).map (fun a => encode12 a.1)
  have hcls (i : Fin 8) (a : S) : a ∈ cls i ↔ c a = i := by
    simp [cls, Finset.mem_toList]
  have hmem (a : Block) (ha : a ∈ S) : encode12 a ∈ colors.flatten := by
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨c ⟨a,ha⟩,rfl⟩, List.mem_map.mpr ?_⟩
    exact ⟨⟨a,ha⟩, (hcls (c ⟨a,ha⟩) ⟨a,ha⟩).mpr rfl, rfl⟩
  refine ⟨colors, ?_⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [colors], ?_⟩,?_⟩,?_⟩
  · intro ms hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    apply disjoint_check
    · simp
    · rw [List.pairwise_map]
      have nd : (cls i).Nodup := (Finset.nodup_toList _).filter _
      exact nd.pairwise_of_forall_ne (fun a ha b hbi hne => by
        by_contra hn
        exact (hc a b hne ((inter12_nonzero_iff _ _).mp hn))
          ((hcls i a).mp ha |>.trans ((hcls i b).mp hbi).symm))
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · have hbase : ∀ m ∈ ([15,17,18,20,24] : List Nat), decode12 m ∈ base ∧ m < 4096 := by
        decide +kernel
      obtain ⟨hbm,hm'⟩ := hbase m hm
      rw [← encode12_decode12 hm']
      exact hmem _ (mem_union_left _ (mem_union_left _ hbm))
    · have hbm : decode12 m ∈ stateOf12 bs := mem_image_of_mem _ (List.mem_toFinset.mpr hm)
      rw [← encode12_decode12 (hb m hm)]
      exact hmem _ (mem_union_left _ (mem_union_right _ hbm))
  · intro j hj
    let x : Point := ⟨j,List.mem_range.mp hj⟩
    let G := cross (stateOf12 bs) \ R
    let mask := fun p : Point × Point => encode12 {p.1,p.2}
    let l := (missing (Row.mk bs colors)).filter (fun m => m.testBit j)
    have ld : l.Nodup := (crossMasks_nodup.filter _).filter _
    have hmiss (m : Nat) (hm : m ∈ l) : ∃ p ∈ G, m = mask p ∧ (p.1 = x ∨ p.2 = x) := by
      have hm' := List.mem_filter.mp hm
      have hm'' := List.mem_filter.mp hm'.1
      obtain ⟨u,v,hu,hv,rfl⟩ := crossMasks_shape m hm''.1
      simp only [Bool.and_eq_true, Bool.not_eq_true, List.contains_iff_mem] at hm''
      have hfree := (mask_free (row := (Row.mk bs colors)) hb _).mp hm''.2.1
      have hp : (u,v) ∈ cross (stateOf12 bs) := cross_mem.mpr ⟨hu,hv,hfree⟩
      have hn : (u,v) ∉ R := by
        intro hr
        have hh : colors.flatten.contains (encode12 {u,v}) = true := List.contains_iff_mem.mpr
          (hmem _ (mem_union_right _ (mem_image_of_mem (fun p : Point × Point => {p.1,p.2}) hr)))
        rw [hh] at hm''
        exact Bool.noConfusion hm''.2.2
      have hx : x ∈ ({u,v} : Block) := (testBit_encode12 _ x).mp hm'.2
      simp only [mem_insert, mem_singleton] at hx
      exact ⟨(u,v),mem_sdiff.mpr ⟨hp,hn⟩,rfl,hx.imp Eq.symm Eq.symm⟩
    have bound (f : Point × Point → Point) (h : ∀ m ∈ l, ∃ p ∈ G, m = mask p ∧ f p = x)
        (hf : (G.filter fun p => f p = x).card ≤ 4) : l.length ≤ 4 := by
      have hsub : l.toFinset ⊆ (G.filter fun p => f p = x).image mask := by
        intro m hm
        obtain ⟨p,hp,rfl,he⟩ := h m (List.mem_toFinset.mp hm)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,he⟩)
      rw [← List.toFinset_card_of_nodup ld]
      exact (card_le_card hsub).trans ((card_image_le).trans hf)
    by_cases hx : x ∈ outer
    · refine bound Prod.snd (fun m hm => ?_) (hfit.2 x)
      obtain ⟨p,hp,e,he⟩ := hmiss m hm
      exact ⟨p,hp,e,he.resolve_left (fun eq => (cross_mem.mp (mem_sdiff.mp hp).1).1 (eq.symm ▸ hx))⟩
    · refine bound Prod.fst (fun m hm => ?_) (hfit.1 x)
      obtain ⟨p,hp,e,he⟩ := hmiss m hm
      exact ⟨p,hp,e,he.resolve_right (fun eq => hx (eq ▸ (cross_mem.mp (mem_sdiff.mp hp).1).2.1))⟩

private abbrev Prof := Fin 10
private abbrev Side := Fin 4

private def profile (p : Prof) : Nat := p.val + 7

private def profLen (p : Prof) : Nat :=
  match p with
  | 0 => 7 | 1 => 9 | 2 => 11 | 3 => 11 | 4 => 13 | 5 => 13 | 6 => 13 | 7 => 15 | 8 => 15 | 9 => 15

private def tripleCount (p : Prof) : Nat :=
  match p with
  | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 5 | 4 => 4 | 5 => 4 | 6 => 4 | 7 => 3 | 8 => 3 | 9 => 3

private def bareList (p : Prof) : List Nat :=
  match p with
  | 0 => [224, 800, 1344, 1664, 2432, 2624, 3104]
  | 1 => [224, 800, 1344, 2432, 2624, 3104, 640, 1152, 1536]
  | 2 => [224, 800, 1344, 2624, 3104, 384, 640, 1152, 2176, 2304, 1536]
  | 3 => [224, 800, 1344, 2688, 3104, 576, 2112, 384, 1152, 2304, 1536]
  | 4 => [224, 800, 1344, 3104, 576, 2112, 384, 640, 1152, 2176, 2304, 1536, 2560]
  | 5 => [224, 800, 1344, 1664, 1056, 2080, 576, 2112, 384, 2176, 2304, 2560, 3072]
  | 6 => [224, 800, 1344, 2688, 1056, 2080, 576, 2112, 384, 1152, 2304, 1536, 3072]
  | 7 => [224, 800, 3104, 320, 576, 1088, 2112, 384, 640, 1152, 2176, 1280, 2304, 1536, 2560]
  | 8 => [224, 800, 1344, 1056, 2080, 576, 2112, 384, 640, 1152, 2176, 2304, 1536, 2560, 3072]
  | 9 => [224, 800, 3136, 1056, 2080, 320, 576, 384, 640, 1152, 2176, 1280, 2304, 1536, 2560]

private theorem bareList_eq (p : Prof) : outerLines (profile p) = bareList p := by
  fin_cases p <;> decide +kernel

private theorem profLen_le (p : Prof) : profLen p ≤ 15 := by
  fin_cases p <;> decide

private theorem outerLength (p : Prof) : (bareList p).length = profLen p := by
  fin_cases p <;> decide

private abbrev Line (p : Prof) := Fin (profLen p)
private abbrev Labels (p : Prof) := Line p → Fin 5

private def bare (p : Prof) (j : Line p) : Nat :=
  (bareList p)[j.val]'(by rw [outerLength]; exact j.isLt)

private theorem bare_spec (p : Prof) :
    (∀ j : Line p, bare p j < 4096 ∧ bare p j &&& 31 = 0 ∧
       count12 (bare p j) = if j.val < tripleCount p then 3 else 2) ∧ Function.Injective (bare p) := by
  fin_cases p <;> decide +kernel

private def words (p : Prof) (l : Labels p) : List Nat :=
  List.ofFn fun j => attachFrame (bare p j) (l j)

private theorem outer_ofFn (p : Prof) : List.ofFn (bare p) = outerLines (profile p) := by
  rw [bareList_eq]
  apply List.ext_getElem
  · simp [outerLength]
  · intro n h h'
    rw [List.getElem_ofFn]
    rfl

private theorem bare_ofFn (p : Prof) : List.ofFn (bare p) = bareList p := by
  apply List.ext_getElem
  · simp [outerLength]
  · intro n h h'
    rw [List.getElem_ofFn]
    rfl

private theorem words_inner (p : Prof) (label : Nat → Fin 5) :
    words p (fun j => label (bare p j)) = innerLines (profile p) label := by
  unfold words innerLines
  rw [← outer_ofFn p, List.map_ofFn]
  rfl

private theorem word_bound (p : Prof) (j : Line p) (a : Fin 5) :
    attachFrame (bare p j) a < 4096 := by
  unfold attachFrame
  split
  · exact Nat.or_lt_two_pow (n := 12) ((bare_spec p).1 j).1
      (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact ((bare_spec p).1 j).1

private theorem words_bound (p : Prof) (l : Labels p) : ∀ m ∈ words p l, m < 4096 := by
  intro m hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact word_bound p j (l j)

private def sideLabel (f : Side) : Fin 5 := f.castLE (by decide)
private def sidePoint (f : Side) : Point := f.castLE (by decide)

private def bitsOf {n : Nat} (f : Fin n → Bool) : Nat :=
  (List.ofFn f).foldr Nat.bit 0

private theorem bitsOf_spec {n : Nat} (f : Fin n → Bool) (j : Nat) :
    (bitsOf f).testBit j = if h : j < n then f ⟨j,h⟩ else false := by
  induction n generalizing j with
  | zero => simp [bitsOf]
  | succ n ih =>
    cases j with
    | zero => simp [bitsOf, List.ofFn_succ, Nat.testBit_bit_zero]
    | succ j =>
      rw [show bitsOf f = Nat.bit (f 0) (bitsOf fun k : Fin n => f k.succ) from by
        simp [bitsOf, List.ofFn_succ]]
      rw [Nat.testBit_bit_succ, ih]
      split <;> split <;> first | rfl | omega

private theorem bitsOf_lt {n : Nat} (f : Fin n → Bool) : bitsOf f < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  simp [bitsOf_spec, Nat.not_lt.mpr hj]

private def rowCode (p : Prof) (l : Labels p) (f : Side) : Nat :=
  bitsOf fun j => l j == sideLabel f

private theorem rowCode_bit (p : Prof) (l : Labels p) (f : Side) (j : Line p) :
    (rowCode p l f).testBit j.val = true ↔ l j = sideLabel f := by
  simp [rowCode, bitsOf_spec, j.isLt]

private theorem rowCode_bound (p : Prof) (l : Labels p) (f : Side) : rowCode p l f < 32768 :=
  (bitsOf_lt _).trans_le (Nat.pow_le_pow_right (by decide) (profLen_le p))

private def stateAt (p : Prof) (l : Labels p) : Blocks := stateOf12 (words p l)

private theorem mem_stateAt {p : Prof} {l : Labels p} {A : Block} :
    A ∈ stateAt p l ↔ ∃ j : Line p, decode12 (attachFrame (bare p j) (l j)) = A := by
  simp only [stateAt, stateOf12, mem_image, List.mem_toFinset, words, List.mem_ofFn]
  constructor
  · rintro ⟨m,⟨j,rfl⟩,hm⟩
    exact ⟨j,hm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,rfl⟩

private theorem bare_test_left (p : Prof) (j : Line p) (v : Nat) (hv : v < 5) :
    (bare p j).testBit v = false := by
  have h := congrArg (fun m : Nat => m.testBit v) ((bare_spec p).1 j).2.1
  rw [Nat.testBit_and, Nat.zero_testBit] at h
  have he : (31 : Nat).testBit v = true := by interval_cases v <;> decide
  simpa [he] using h

private theorem attach_outer (p : Prof) (j : Line p) (a : Fin 5) :
    attachFrame (bare p j) a &&& 4064 = bare p j := by
  apply Nat.eq_of_testBit_eq
  intro v
  rw [Nat.testBit_and]
  by_cases hv : v < 5
  · have hz : (4064 : Nat).testBit v = false := by interval_cases v <;> decide
    simp [hz, bare_test_left p j v hv]
  by_cases hu : v < 12
  · have ho : (4064 : Nat).testBit v = true := by interval_cases v <;> decide
    have hne : a.val ≠ v := by have := a.isLt; omega
    by_cases ha : a.val < 4
    · simp only [attachFrame, if_pos ha, ho, Bool.and_true, Nat.testBit_or,
        Nat.testBit_two_pow, decide_eq_false hne, Bool.or_false]
    · simp only [attachFrame, if_neg ha, ho, Bool.and_true]
  · have hz : (4064 : Nat).testBit v = false := Nat.testBit_lt_two_pow
      ((by decide : 4064 < 2^12).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
    have hz' : (bare p j).testBit v = false := Nat.testBit_lt_two_pow
      (((bare_spec p).1 j).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
    simp [hz,hz']

private theorem attach_word_inj (p : Prof) (l : Labels p) :
    Function.Injective (fun j => attachFrame (bare p j) (l j)) := by
  intro j k he
  apply (bare_spec p).2
  simpa only [attach_outer] using congrArg (fun m : Nat => m &&& 4064) he

private theorem attach_split (p : Prof) (j : Line p) (a : Fin 5) :
    decode12 (attachFrame (bare p j) a) =
      if a.val < 4 then insert (a.castLE (by decide)) (decode12 (bare p j)) else decode12 (bare p j) := by
  unfold attachFrame
  split
  next ha =>
    ext x
    simp only [if_pos ha, decode12, mem_filter, mem_univ, true_and, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, mem_insert,
      Fin.ext_iff, Fin.val_castLE]
    tauto
  next ha => simp [ha]

private theorem attach_perm {p : Prof} (e : Point ≃ Point) (he : respects e)
    (q : Equiv.Perm (Line p)) (f : Equiv.Perm (Fin 5))
    (hf : ∀ x : Fin 5, e (x.castLE (by decide)) = (f x).castLE (by decide))
    (hfixed : f 4 = 4)
    (hp : ∀ j, (decode12 (bare p j)).map e.toEmbedding = decode12 (bare p (q j)))
    (l : Labels p) :
    stateAt p (fun j => f (l (q.symm j))) = (stateAt p l).image (map e.toEmbedding) := by
  have h (j : Line p) : (decode12 (attachFrame (bare p j) (l j))).map e.toEmbedding =
      decode12 (attachFrame (bare p (q j)) (f (l j))) := by
    have hlt (a : Fin 5) : (f a).val < 4 ↔ a.val < 4 := by
      have aux (x : Fin 5) : x.val < 4 ↔ x ≠ 4 := by
        have := x.isLt
        simp only [ne_eq, Fin.ext_iff]
        omega
      rw [aux,aux]
      exact ⟨fun h eq => h ((congrArg f eq).trans hfixed),
        fun h eq => h (f.injective (eq.trans hfixed.symm))⟩
    rw [attach_split, attach_split]
    by_cases ha : (l j).val < 4
    · rw [if_pos ha, if_pos ((hlt _).mpr ha), map_insert, hp]
      simp only [Equiv.coe_toEmbedding, hf]
    · rw [if_neg ha, if_neg (mt (hlt _).mp ha), hp]
  ext A
  simp only [mem_image, mem_stateAt]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨_, ⟨q.symm j, rfl⟩, ?_⟩
    simpa [q.apply_symm_apply] using h (q.symm j)
  · rintro ⟨B, ⟨j,rfl⟩, rfl⟩
    exact ⟨q j, by simpa using (h j).symm⟩

private abbrev Tag := Nat × Fin 8

private def pickColor (c i : Nat) : Fin 8 := ⟨(c >>> (3*i)) % 8, Nat.mod_lt _ (by decide)⟩
private def baseTags : List Tag := [(15,0),(17,1),(18,2),(20,3),(24,4)]
private def render (ts : List Tag) : List (List Nat) :=
  List.ofFn fun c : Fin 8 => (ts.filter fun t => t.2 == c).map Prod.fst

private def uniqueAt (ts : List Tag) (v : Nat) : Bool :=
  decide (((ts.filter fun t => t.1.testBit v).map Prod.snd).Nodup)

private theorem render_member (ts : List Tag) (m : Nat) :
    m ∈ (render ts).flatten ↔ ∃ c, (m,c) ∈ ts := by
  constructor
  · intro hm
    obtain ⟨xs,hm,hx⟩ := List.mem_flatten.mp hm
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hm
    obtain ⟨⟨a,i⟩,h,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,(List.mem_filter.mp h).1⟩
  · rintro ⟨c,hc⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨c,rfl⟩,
      List.mem_map.mpr ⟨(m,c),List.mem_filter.mpr ⟨hc,by simp⟩,rfl⟩⟩

private theorem render_disjoint (ts : List Tag)
    (hb : ∀ t ∈ ts, t.1 < 4096)
    (hu : ∀ v < 12, uniqueAt ts v = true) :
    (render ts).all (fun xs => pairwiseDisjoint xs 0) = true := by
  apply List.all_eq_true.mpr
  intro xs hx
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hx
  apply disjoint_check
  · simp
  · rw [List.pairwise_map]
    have aux (ts' : List Tag) (hsub : ∀ t ∈ ts', t.1 < 4096)
        (huniq : ∀ v < 12, uniqueAt ts' v = true) :
        (ts'.filter fun t => t.2 == c).Pairwise (fun a b => a.1 &&& b.1 = 0) := by
      induction ts' with
      | nil => simp
      | cons t ts' ih =>
        have ht (v : Nat) (hv : v < 12) :
            ((ts'.filter fun t => t.1.testBit v).map Prod.snd).Nodup := by
          have h := of_decide_eq_true (huniq v hv)
          rw [List.filter_cons] at h
          split at h
          · exact (List.nodup_cons.mp h).2
          · exact h
        have hi := ih (fun s hs => hsub s (List.mem_cons_of_mem _ hs))
          fun v hv => decide_eq_true (ht v hv)
        rw [List.filter_cons]
        split
        next htc =>
          apply List.pairwise_cons.mpr
          refine ⟨?_,hi⟩
          intro s hs
          apply Nat.eq_of_testBit_eq
          intro v
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hv : v < 12
          · by_cases hm : t.1.testBit v = true
            · have h := of_decide_eq_true (huniq v hv)
              rw [List.filter_cons, if_pos hm, List.map_cons, List.nodup_cons] at h
              have hs' := List.mem_filter.mp hs
              by_cases hsbit : s.1.testBit v = true
              · have he : s.2 = t.2 := (beq_iff_eq.mp hs'.2).trans (beq_iff_eq.mp htc).symm
                exact False.elim (h.1 (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs'.1,hsbit⟩,he⟩))
              · simp [Bool.eq_false_iff.mpr hsbit]
            · simp [Bool.eq_false_iff.mpr hm]
          · have hzero : t.1.testBit v = false := Nat.testBit_lt_two_pow
              ((hsub t List.mem_cons_self).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
            simp [hzero]
        next => exact hi
    exact aux ts hb hu

private def rowPoints (p : Prof) (r : Nat) : Nat :=
  (List.ofFn fun j : Line p => if r.testBit j.val then bare p j else 0).foldr (· ||| ·) 0

private theorem fold_or_bit (xs : List Nat) (v : Nat) :
    ((xs.foldr (· ||| ·) 0) : Nat).testBit v = true ↔ ∃ m ∈ xs, m.testBit v = true := by
  induction xs with
  | nil => simp
  | cons m ms ih => simp [Nat.testBit_or, Bool.or_eq_true, ih]

private theorem rowPoints_bit (p : Prof) (r v : Nat) :
    (rowPoints p r).testBit v = true ↔
      ∃ j : Line p, r.testBit j.val = true ∧ (bare p j).testBit v = true := by
  rw [rowPoints, fold_or_bit]
  constructor
  · rintro ⟨m,hm,hbit⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
    by_cases h : r.testBit j.val = true
    · exact ⟨j,h,by simpa [h] using hbit⟩
    · simp [h] at hbit
  · rintro ⟨j,h,hbit⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,by simpa [h] using hbit⟩

private structure Template where
  edges : Nat
  colors : Nat
  extraColors : Nat
  bans : Nat

private def chosenCross (t : Template) : List Nat :=
  ((crossMasks.zipIdx).filter fun p => t.edges.testBit p.2).map Prod.fst

private def extraTags (t : Template) : List Tag :=
  (chosenCross t).zipIdx.map fun (m,i) => (m,pickColor t.extraColors i)

private def staticTags (t : Template) : List Tag := baseTags ++ extraTags t

private def tags (p : Prof) (t : Template) (l : Labels p) : List Tag :=
  staticTags t ++ List.ofFn fun j : Line p =>
    (attachFrame (bare p j) (l j),pickColor t.colors j.val)

private def coneLabel (p : Prof) : Labels p := fun _ => 4

private def colorAtSide (p : Prof) (t : Template) (f : Side) (r : Nat) : Bool :=
  decide ((((staticTags t).filter fun x => x.1.testBit f.val).map Prod.snd ++
    ((List.finRange (profLen p)).filter (fun j => r.testBit j.val)).map
      (fun j => pickColor t.colors j.val)).Nodup)

private theorem attach_sidebit (p : Prof) (j : Line p) (l : Fin 5) (f : Side) :
    (attachFrame (bare p j) l).testBit f.val = (l == sideLabel f) := by
  have hf := f.isLt
  have h : l.val = f.val ↔ l = sideLabel f := by simp [sideLabel, Fin.ext_iff]
  by_cases hl : l.val < 4
  · rw [attachFrame, if_pos hl, Nat.testBit_or, bare_test_left p j f.val (by omega),
      Bool.false_or, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, beq_iff_eq] using h
  · have hn : l ≠ sideLabel f := fun he => hl (by simpa [sideLabel,he] using hf)
    simp [attachFrame, hl, bare_test_left p j f.val (by omega), hn]

private theorem attach_otherbit (p : Prof) (j : Line p) (l : Fin 5) (v : Nat)
    (h : 4 ≤ v) : (attachFrame (bare p j) l).testBit v = (bare p j).testBit v := by
  by_cases ht : l.val < 4
  · simp [attachFrame, ht, Nat.testBit_or, Nat.testBit_two_pow, show l.val ≠ v by omega]
  · simp [attachFrame,ht]

private theorem uniqueAt_side (p : Prof) (l : Labels p) (t : Template) (f : Side) :
    uniqueAt (tags p t l) f.val = colorAtSide p t f (rowCode p l f) := by
  simp only [uniqueAt, colorAtSide, tags, List.filter_append, List.map_append]
  have ofFn_map (g : Line p → Tag) : List.ofFn g = (List.finRange (profLen p)).map g := by
    rw [List.finRange, List.map_ofFn]
    rfl
  have h :
      ((List.ofFn fun j : Line p => (attachFrame (bare p j) (l j),pickColor t.colors j.val)).filter
        (fun x => x.1.testBit f.val)).map Prod.snd =
      ((List.finRange (profLen p)).filter (fun j => (rowCode p l f).testBit j.val)).map
        (fun j => pickColor t.colors j.val) := by
    rw [ofFn_map, List.filter_map, List.map_map]
    congr 2
    funext j
    simp only [Function.comp_apply, attach_sidebit, rowCode, bitsOf_spec, dif_pos j.isLt]
  rw [h]

private theorem uniqueAt_fixed (p : Prof) (l : Labels p) (t : Template) (v : Nat) (hv : 4 ≤ v) :
    uniqueAt (tags p t l) v = uniqueAt (tags p t (coneLabel p)) v := by
  simp only [uniqueAt, tags, List.filter_append, List.map_append]
  let A (k : Labels p) (j : Line p) := (attachFrame (bare p j) (k j),pickColor t.colors j.val)
  have h (k : Labels p) :
      ((List.ofFn (A k)).filter (fun t => t.1.testBit v)).map Prod.snd =
        ((List.finRange (profLen p)).filter (fun j => (bare p j).testBit v)).map
          (fun j => pickColor t.colors j.val) := by
    have he : List.ofFn (A k) = (List.finRange (profLen p)).map (A k) := by
      rw [List.finRange, List.map_ofFn]
      rfl
    rw [he, List.filter_map, List.map_map]
    congr 1
    apply congrArg (fun q : Line p → Bool => (List.finRange (profLen p)).filter q)
    funext j
    exact attach_otherbit p j (k j) v hv
  rw [h l, h (coneLabel p)]

private abbrev Left := Fin 5
private abbrev Right := Fin 7

private def crossAt (x : Left) (y : Right) : Nat :=
  (2 ^ x.val) ||| (2 ^ (y.val + 5))

private theorem crossMasks_list :
    crossMasks = (List.finRange 5).flatMap fun x => (List.finRange 7).map (crossAt x) := by
  decide +kernel

private theorem crossMasks_nth (x : Left) (y : Right) :
    crossMasks[7 * x.val + y.val]? = some (crossAt x y) := by
  revert x y
  decide +kernel

private theorem crossAt_bound (x : Left) (y : Right) : crossAt x y < 4096 := by
  revert x y
  decide +kernel

private theorem crossAt_bit (x : Left) (y : Right) (v : Nat) :
    (crossAt x y).testBit v = true ↔ x.val = v ∨ y.val + 5 = v := by
  simp [crossAt, Nat.testBit_or, Nat.testBit_two_pow]

private def edgeAt (t : Template) (x : Left) (y : Right) : Bool :=
  t.edges.testBit (7*x.val + y.val)

private theorem tagged_edge (t : Template) (x : Left) (y : Right) (h : edgeAt t x y = true) :
    ∃ c, (crossAt x y,c) ∈ extraTags t := by
  have hm : crossAt x y ∈ chosenCross t := by
    apply List.mem_map.mpr
    refine ⟨(crossAt x y, 7*x.val+y.val),List.mem_filter.mpr ⟨?_,h⟩,rfl⟩
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (crossMasks_nth x y)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨_,List.mem_map.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩⟩

private theorem extraTag_shape (t : Template) (tag : Tag) (h : tag ∈ extraTags t) :
    ∃ x : Left, ∃ y : Right, tag.1 = crossAt x y := by
  obtain ⟨⟨m,i⟩,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm))
  have hcm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hp).1)
  rw [he,crossMasks_list] at hcm
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hcm
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨x,y,rfl⟩

private theorem tags_bound (p : Prof) (t : Template) (l : Labels p) :
    ∀ tag ∈ tags p t l, tag.1 < 4096 := by
  intro tag htag
  rcases List.mem_append.mp htag with h | h
  · rcases List.mem_append.mp h with h | h
    · have H : ∀ tag ∈ baseTags, tag.1 < 4096 := by decide +kernel
      exact H tag h
    · obtain ⟨x,y,e⟩ := extraTag_shape t tag h
      rw [e]
      exact crossAt_bound x y
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact word_bound p j (l j)

private def missLeft (t : Template) (x : Left) (pt : Nat) : List Right :=
  (List.finRange 7).filter (fun y => !(edgeAt t x y || pt.testBit (y.val + 5)))

private def allPoints (ps : List Nat) : Nat := ps.foldr (· ||| ·) 0

private def coneOK (p : Prof) (t : Template) : Bool :=
  (List.range 12).all (uniqueAt (tags p t (coneLabel p))) && (missLeft t 4 0).length ≤ 4

private def sideOK (p : Prof) (t : Template) (f : Side) (r : Nat) : Bool :=
  colorAtSide p t f r && (missLeft t (sideLabel f) (rowPoints p r)).length ≤ 4

private def attend (t : Template) (y : Right) : Bool :=
  (List.finRange 5).any (fun x => edgeAt t x y)

private def rightOK (t : Template) (pt : Nat) : Bool :=
  (List.finRange 7).all fun y => pt.testBit (y.val + 5) || attend t y

private theorem no_missing_tag (p : Prof) (t : Template) (l : Labels p) (x : Left) (y : Right)
    (h : edgeAt t x y = true) : crossAt x y ∉ missing (Row.mk (words p l) (render (tags p t l))) := by
  intro hm
  obtain ⟨c,hc⟩ := tagged_edge t x y h
  have htag : (crossAt x y,c) ∈ tags p t l :=
    List.mem_append_left _ (List.mem_append_right _ hc)
  have hmem := (render_member (tags p t l) (crossAt x y)).mpr ⟨c,htag⟩
  have hfalse := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).2
  rw [List.contains_iff_mem.mpr hmem] at hfalse
  cases hfalse

private def rowsPointUnion (p : Prof) (l : Labels p) : Nat :=
  allPoints (List.ofFn fun f : Side => rowPoints p (rowCode p l f))

private theorem no_missing_row (p : Prof) (l : Labels p) (cs : List (List Nat)) (f : Side)
    (y : Right) (h : (rowPoints p (rowCode p l f)).testBit (y.val + 5) = true) :
    crossAt (sideLabel f) y ∉ missing (Row.mk (words p l) cs) := by
  obtain ⟨j,hr,hj⟩ := (rowPoints_bit p _ _).mp h
  have hl : l j = sideLabel f := (rowCode_bit p l f j).mp hr
  have hf : (attachFrame (bare p j) (l j)).testBit f.val = true :=
    (attach_sidebit p j (l j) f).trans (beq_iff_eq.mpr hl)
  have hy : (attachFrame (bare p j) (l j)).testBit (y.val+5) = true := by
    rw [attach_otherbit p j (l j) _ (by omega)]
    exact hj
  have hword : attachFrame (bare p j) (l j) ∈ words p l :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  have hmask : attachFrame (bare p j) (l j) &&& crossAt (sideLabel f) y = crossAt (sideLabel f) y := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and]
    by_cases hv : (crossAt (sideLabel f) y).testBit v = true
    · rw [hv,Bool.and_true]
      rcases (crossAt_bit _ _ _).mp hv with he | he
      · simpa [← he,sideLabel] using hf
      · simpa [← he] using hy
    · have hf' := Bool.eq_false_iff.mpr hv
      simp [hf']
  intro hm
  have hfree := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
  have hbot := List.all_eq_true.mp hfree _ hword
  rw [hmask] at hbot
  simp at hbot

private theorem template_sound (p : Prof) (t : Template) (l : Labels p)
    (hc : coneOK p t = true)
    (hs : ∀ f : Side, sideOK p t f (rowCode p l f) = true)
    (hr : rightOK t (rowsPointUnion p l) = true) :
    ∃ cs, checkColors (words p l) cs = true := by
  let ts := tags p t l
  let cs := render ts
  rcases Bool.and_eq_true_iff.mp hc with ⟨huniq,hcone⟩
  have hleft (f : Side) := Bool.and_eq_true_iff.mp (hs f)
  refine ⟨cs, ?_⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [cs,render], ?_⟩,?_⟩,?_⟩
  · exact List.all_eq_true.mp (render_disjoint ts (tags_bound p t l) (fun v hv => by
      by_cases h : v < 4
      · rw [← show (⟨v,h⟩ : Side).val = v from rfl, uniqueAt_side]
        exact (hleft ⟨v,h⟩).1
      · have hv4 : 4 ≤ v := by omega
        rw [uniqueAt_fixed p l t v hv4]
        exact List.all_eq_true.mp huniq v (List.mem_range.mpr hv)))
  · intro m hm
    apply (render_member ts m).mpr
    rcases List.mem_append.mp hm with hm | hm
    · have hb : ∀ m ∈ ([15,17,18,20,24] : List Nat), ∃ c, (m,c) ∈ baseTags := by
        decide +kernel
      obtain ⟨c,h⟩ := hb m hm
      exact ⟨c,List.mem_append_left _ (List.mem_append_left _ h)⟩
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨_,List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  · intro v hv
    let ms := (missing (Row.mk (words p l) cs)).filter (fun m => m.testBit v)
    have nd : ms.Nodup := (crossMasks_nodup.filter _).filter _
    have get (m : Nat) (h : m ∈ ms) :
        ∃ x : Left, ∃ y : Right, m = crossAt x y ∧
          (x.val = v ∨ y.val + 5 = v) ∧ m ∈ missing (Row.mk (words p l) cs) := by
      have hm := List.mem_filter.mp h
      have hh := (List.mem_filter.mp hm.1).1
      rw [crossMasks_list] at hh
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hh
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨x,y,rfl,(crossAt_bit _ _ _).mp hm.2,hm.1⟩
    have leftBound (x : Left) (hx : x.val = v) (pt : Nat)
        (hp : ∀ y : Right, pt.testBit (y.val + 5) = true →
          crossAt x y ∉ missing (Row.mk (words p l) cs))
        (hn : (missLeft t x pt).length ≤ 4) : ms.length ≤ 4 := by
      have sub : ms.toFinset ⊆ ((missLeft t x pt).map (crossAt x)).toFinset := by
        intro m hm
        obtain ⟨u,y,rfl,he,hms⟩ := get m (List.mem_toFinset.mp hm)
        have hux : u = x := Fin.ext ((he.resolve_right (by have := x.isLt; omega)).trans hx.symm)
        subst u
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩
        have h₁ := Bool.eq_false_iff.mpr (fun h => no_missing_tag p t l x y h hms)
        have h₂ := Bool.eq_false_iff.mpr (fun h => hp y h hms)
        simp [h₁,h₂]
      rw [← List.toFinset_card_of_nodup nd]
      exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (by simpa using hn))
    by_cases hv5 : v < 5
    · by_cases hv4 : v < 4
      · let f : Side := ⟨v,hv4⟩
        exact leftBound (sideLabel f) rfl _ (no_missing_row p l cs f) (of_decide_eq_true (hleft f).2)
      · have h : v = 4 := by omega
        exact leftBound 4 h.symm 0 (by simp) (of_decide_eq_true hcone)
    · let y : Right := ⟨v-5,by have := List.mem_range.mp hv; omega⟩
      have hy : y.val + 5 = v := by dsimp [y]; omega
      have covered : ∃ x : Left, crossAt x y ∉ missing (Row.mk (words p l) cs) := by
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hr y (by simp)) with h | h
        · obtain ⟨pt,hp,hbit⟩ := (fold_or_bit _ _).mp h
          obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
          exact ⟨sideLabel f,no_missing_row p l cs f y hbit⟩
        · obtain ⟨x,_,hx⟩ := List.any_eq_true.mp h
          exact ⟨x,no_missing_tag p t l x y hx⟩
      obtain ⟨a,ha⟩ := covered
      have sub : ms.toFinset ⊆ ((univ.erase a).image (fun x : Left => crossAt x y)) := by
        intro m hm
        obtain ⟨x,z,rfl,he,hm'⟩ := get m (List.mem_toFinset.mp hm)
        have hzy : z = y := Fin.ext (by have hz := he.resolve_left (by have := x.isLt; omega); omega)
        subst z
        exact mem_image.mpr ⟨x,mem_erase.mpr ⟨fun h => ha (h ▸ hm'),mem_univ _⟩,rfl⟩
      rw [← List.toFinset_card_of_nodup nd]
      refine (card_le_card sub).trans (card_image_le.trans ?_)
      simp

private def framePerm (f : Equiv.Perm (Fin 5)) : Equiv.Perm Point where
  toFun x := if h : x.val < 5 then (f ⟨x.val,h⟩).castLE (by decide) else x
  invFun x := if h : x.val < 5 then (f.symm ⟨x.val,h⟩).castLE (by decide) else x
  left_inv x := by
    by_cases h : x.val < 5
    · simp [h, (f ⟨x.val,h⟩).isLt]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < 5
    · simp [h, (f.symm ⟨x.val,h⟩).isLt]
    · simp [h]

private lemma framePerm_respects (f : Equiv.Perm (Fin 5)) (hf : f 4 = 4) :
    respects (framePerm f) := by
  intro x
  by_cases hx : x.val < 5
  · let a : Fin 5 := ⟨x.val,hx⟩
    have hEq : (f a).val = 4 ↔ a.val = 4 := by
      constructor
      · intro h
        exact congrArg Fin.val (f.injective ((Fin.ext h : f a = 4).trans hf.symm))
      · intro h
        exact congrArg Fin.val ((congrArg f (Fin.ext h : a = 4)).trans hf)
    have hlt : (f a).val < 4 ↔ a.val < 4 := by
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

private theorem respects_refl : respects (Equiv.refl Point) := fun _ => rfl

private theorem respects_trans {e f : Point ≃ Point} (he : respects e) (hf : respects f) :
    respects (e.trans f) := fun x => (hf (e x)).trans (he x)

private theorem relabel_trans (p : Prof) (l l' l'' : Labels p)
    (e f : Point ≃ Point)
    (h : stateAt p l' = (stateAt p l).image (map e.toEmbedding))
    (h' : stateAt p l'' = (stateAt p l').image (map f.toEmbedding)) :
    stateAt p l'' = (stateAt p l).image (map (e.trans f).toEmbedding) := by
  rw [h',h,image_image]
  exact congrArg (fun g => (stateAt p l).image g) (funext (map_twice e f))

private theorem cast_side_inj : Function.Injective sideLabel := by
  intro a b h
  exact Fin.ext (congrArg (Fin.val : Fin 5 → Nat) h)

private def swapRows (p : Prof) (a b : Side) (l : Labels p) : Labels p :=
  fun j => Equiv.swap (sideLabel a) (sideLabel b) (l j)

private theorem swap_rel (p : Prof) (a c : Side) (l : Labels p) :
    ∃ e : Point ≃ Point, respects e ∧
      stateAt p (swapRows p a c l) = (stateAt p l).image (map e.toEmbedding) := by
  let f := Equiv.swap (sideLabel a) (sideLabel c)
  have h4 : f 4 = 4 := Equiv.swap_apply_of_ne_of_ne
    (by have := a.isLt; simp [sideLabel,Fin.ext_iff]; omega)
    (by have := c.isLt; simp [sideLabel,Fin.ext_iff]; omega)
  refine ⟨framePerm f,framePerm_respects f h4,?_⟩
  apply attach_perm (framePerm f) (framePerm_respects f h4) (Equiv.refl (Line p)) f
  · intro x
    simp [framePerm, x.isLt]
  · exact h4
  · intro j
    have hfix (x : Point) (hx : x ∈ decode12 (bare p j)) : framePerm f x = x := by
      have ht := (mem_filter.mp hx).2
      by_cases h : x.val < 5
      · rw [bare_test_left p j _ h] at ht
        contradiction
      · simp [framePerm,h]
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_map.mp h
      change framePerm f y = x at e
      rw [hfix y hy] at e
      rwa [← e]
    · intro h
      exact mem_map.mpr ⟨x,h,hfix x h⟩

private theorem swap_code (p : Prof) (a b f : Side) (l : Labels p) :
    rowCode p (swapRows p a b l) f = rowCode p l (Equiv.swap a b f) := by
  unfold rowCode
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, swapRows]
  rw [Equiv.swap_apply_eq_iff]
  congr 1
  by_cases h : f = a
  · subst f; simp
  by_cases h' : f = b
  · subst f; simp
  rw [Equiv.swap_apply_of_ne_of_ne h h',
    Equiv.swap_apply_of_ne_of_ne (fun e => h (cast_side_inj e))
      (fun e => h' (cast_side_inj e))]

private def linePos (w i : Nat) : Nat := (w >>> (4*i)) &&& 15

private def checkAction (p : Prof) (w q : Nat) : Bool :=
  checkPerm w &&
  (List.range 5).all (fun x => pos w x == x) &&
  ((List.range (profLen p)).map (linePos q)).all (fun j => j < profLen p) &&
  decide (((List.range (profLen p)).map (linePos q)).Nodup) &&
  (List.finRange (profLen p)).all (fun j =>
    if h : linePos q j.val < profLen p then moveMask w (bare p j) == bare p ⟨linePos q j.val, h⟩
    else false)

private def moveCodeAux (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, i, r =>
    if r == 0 then 0 else
      (if r &&& 1 == 1 then 1 <<< linePos q i else 0) ||| moveCodeAux q k (i + 1) (r >>> 1)

private theorem moveCodeAux_bit (q k i r v : Nat) :
    (moveCodeAux q k i r).testBit v = true ↔
      ∃ d < k, r.testBit d = true ∧ linePos q (i + d) = v := by
  induction k generalizing i r with
  | zero => simp [moveCodeAux]
  | succ k ih =>
    unfold moveCodeAux
    by_cases hr : r = 0
    · subst hr; simp
    · have hr' : (r == 0) = false := beq_false_of_ne hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih]
      have hbit0 : (r &&& 1 == 1) = r.testBit 0 := by
        simp [Nat.testBit, Nat.shiftRight_zero]
      constructor
      · rintro (h | ⟨d, hd, htd, hlp⟩)
        · rw [hbit0] at h
          cases h0 : r.testBit 0
          · simp [h0] at h
          · simp only [h0, ↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
              decide_eq_true_eq] at h
            exact ⟨0, Nat.zero_lt_succ k, h0, by simpa using h⟩
        · refine ⟨d + 1, Nat.succ_lt_succ hd, ?_, ?_⟩
          · rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d] at htd
          · rwa [Nat.add_assoc, Nat.add_comm 1 d] at hlp
      · rintro ⟨d, hd, htd, hlp⟩
        cases d with
        | zero =>
          left
          rw [Nat.add_zero] at hlp
          rw [hbit0, htd]
          simp [Nat.shiftLeft_eq, hlp]
        | succ d =>
          right
          refine ⟨d, Nat.lt_of_succ_lt_succ hd, ?_, ?_⟩
          · rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d]
          · rwa [Nat.add_assoc, Nat.add_comm 1 d]

private def moveCode (p : Prof) (q r : Nat) : Nat :=
  moveCodeAux q (profLen p) 0 r

private theorem moveCode_bit (p : Prof) (q r v : Nat) :
    (moveCode p q r).testBit v = true ↔
      ∃ j : Line p, r.testBit j.val = true ∧ linePos q j.val = v := by
  unfold moveCode
  rw [moveCodeAux_bit]
  constructor
  · rintro ⟨d, hd, htd, hlp⟩
    exact ⟨⟨d, hd⟩, htd, by simpa using hlp⟩
  · rintro ⟨j, hj, hlp⟩
    exact ⟨j.val, j.isLt, hj, by simpa using hlp⟩

private theorem outer_rel {p : Prof} {w q : Nat} (h : checkAction p w q = true) (l : Labels p) :
    ∃ (l' : Labels p) (e : Point ≃ Point), respects e ∧
      stateAt p l' = (stateAt p l).image (map e.toEmbedding) ∧
      ∀ f : Side, rowCode p l' f = moveCode p q (rowCode p l f) := by
  simp only [checkAction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hw,hfix⟩,hb⟩,hn⟩,hmove⟩ := h
  obtain ⟨e,he,hev⟩ := perm_of_check hw
  let F : Line p → Line p := fun j =>
    ⟨linePos q j.val, hb _ (List.mem_map_of_mem (List.mem_range.mpr j.isLt))⟩
  have hF : Function.Injective F := by
    intro j k hh
    exact Fin.ext ((List.inj_on_of_nodup_map hn) (List.mem_range.mpr j.isLt)
      (List.mem_range.mpr k.isLt) (congrArg Fin.val hh))
  let permL : Equiv.Perm (Line p) := Equiv.ofBijective F ⟨hF,Finite.injective_iff_surjective.mp hF⟩
  have hp (j : Line p) : (permL j).val = linePos q j.val := rfl
  let l' : Labels p := fun j => l (permL.symm j)
  refine ⟨l',e,he,?_,?_⟩
  · apply attach_perm e he permL (Equiv.refl (Fin 5)) _ rfl _ l
    · intro x
      apply Fin.ext
      rw [hev]
      exact hfix x.val (List.mem_range.mpr x.isLt)
    · intro j
      rw [← moveMask_decode hev]
      have hm := hmove j (by simp)
      have hjlt : linePos q j.val < profLen p := (permL j).isLt
      simp only [dif_pos hjlt] at hm
      rw [beq_iff_eq.mp hm]
      rfl
  · intro f
    apply Nat.eq_of_testBit_eq
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [moveCode_bit]
    by_cases hv : v < profLen p
    · let j : Line p := ⟨v,hv⟩
      change (rowCode p l' f).testBit j.val = true ↔ _
      rw [rowCode_bit]
      constructor
      · intro hj
        exact ⟨permL.symm j,(rowCode_bit _ _ _ _).mpr hj,by rw [← hp,permL.apply_symm_apply]⟩
      · rintro ⟨k,hk,hv'⟩
        have heq : permL k = j := Fin.ext ((hp k).trans hv')
        rw [← heq]
        simpa [l'] using (rowCode_bit _ _ _ _).mp hk
    · have hz := Nat.testBit_lt_two_pow
        ((bitsOf_lt (fun j : Line p => l' j == sideLabel f)).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : profLen p ≤ v)))
      change (rowCode p l' f).testBit v = false at hz
      rw [hz]
      constructor
      · intro hn
        cases hn
      · rintro ⟨k,_,hk⟩
        have hlt := (permL k).isLt
        rw [hp k, hk] at hlt
        omega

private def rankRows (r : Side → Nat) : Nat :=
  35184372088832 * r 0 + 1073741824 * r 1 + 32768 * r 2 + r 3

private theorem rank_lt {r s : Side → Nat} (hr : ∀ f, r f < 32768) (hs : ∀ f, s f < 32768)
    (f : Side) (hpre : ∀ g : Side, g.val < f.val → r g = s g) (h : r f < s f) :
    rankRows r < rankRows s := by
  unfold rankRows
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  fin_cases f
  · change r 0 < s 0 at h
    omega
  · have e0 := hpre 0 (by decide)
    change r 1 < s 1 at h
    omega
  · have e0 := hpre 0 (by decide)
    have e1 := hpre 1 (by decide)
    change r 2 < s 2 at h
    omega
  · have e0 := hpre 0 (by decide)
    have e1 := hpre 1 (by decide)
    have e2 := hpre 2 (by decide)
    change r 3 < s 3 at h
    omega

private def Rel (p : Prof) (l l' : Labels p) : Prop :=
  ∃ e : Point ≃ Point, respects e ∧ stateAt p l' = (stateAt p l).image (map e.toEmbedding)

private def Maximal (p : Prof) (l : Labels p) : Prop :=
  ∀ k : Labels p, Rel p l k → rankRows (rowCode p k) ≤ rankRows (rowCode p l)

private theorem state_refl (S : Blocks) :
    S = S.image (map (Equiv.refl Point).toEmbedding) := by
  have h : (map (Equiv.refl Point).toEmbedding : Block → Block) = id :=
    funext fun A => Finset.map_refl
  rw [h,image_id]

private theorem max_relabel (p : Prof) (l : Labels p) :
    ∃ k : Labels p, Rel p l k ∧ Maximal p k := by
  classical
  let S : Set (Labels p) := {k | Rel p l k}
  have hS : l ∈ S := by
    exact ⟨Equiv.refl _,respects_refl,state_refl (stateAt p l)⟩
  obtain ⟨k,hk,hmax⟩ := Set.exists_max_image S (fun x => rankRows (rowCode p x))
    (Set.toFinite S) ⟨l,hS⟩
  have hr : Rel p l k := hk
  refine ⟨k,hr,fun u hu => hmax u ?_⟩
  obtain ⟨e,he,hs⟩ := hr
  obtain ⟨f,hf,hs'⟩ := hu
  exact ⟨e.trans f,respects_trans he hf,relabel_trans p _ _ _ e f hs hs'⟩

private theorem rows_sorted {p : Prof} {l : Labels p} (h : Maximal p l) (a c : Side)
    (hac : a.val < c.val) : rowCode p l c ≤ rowCode p l a := by
  by_contra! hn
  apply (not_lt_of_ge (h (swapRows p a c l) (swap_rel p a c l)))
  apply rank_lt (rowCode_bound p _) (rowCode_bound p _) a
  · intro f hf
    rw [swap_code,Equiv.swap_apply_of_ne_of_ne (by
      intro he; subst f; omega) (by intro he; subst f; omega)]
  · simpa only [swap_code, Equiv.swap_apply_left] using hn

private theorem rows_canonical {p : Prof} {l : Labels p} (h : Maximal p l)
    (w q : Nat) (hq : checkAction p w q = true) (f : Side)
    (hp : ∀ g : Side, g.val < f.val → moveCode p q (rowCode p l g) = rowCode p l g) :
    moveCode p q (rowCode p l f) ≤ rowCode p l f := by
  obtain ⟨k,e,he,hr,hcode⟩ := outer_rel hq l
  by_contra! hn
  apply (not_lt_of_ge (h k ⟨e,he,hr⟩))
  apply rank_lt (rowCode_bound p _) (rowCode_bound p _) f
  · intro g hg
    rw [hcode,hp g hg]
  · rwa [hcode]

private theorem rows_upper {p : Prof} {l : Labels p} (h : Maximal p l)
    (w q : Nat) (hq : checkAction p w q = true) (f : Side) :
    moveCode p q (rowCode p l f) ≤ rowCode p l 0 := by
  obtain ⟨k,e,he,hr,hcode⟩ := outer_rel hq l
  obtain ⟨e',he',hr'⟩ := swap_rel p f 0 k
  by_contra! hn
  apply (not_lt_of_ge (h (swapRows p f 0 k) ⟨e.trans e',respects_trans he he',
    relabel_trans p l k _ e e' hr hr'⟩))
  apply rank_lt (rowCode_bound p _) (rowCode_bound p _) (0 : Side)
  · intro g hg
    exact False.elim (Nat.not_lt_zero _ hg)
  · rwa [swap_code,Equiv.swap_apply_right,hcode]

private def matchingRows : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m :: ms => (matchingRows ms).flatMap fun (r,pt) =>
      (Nat.bit false r,pt) ::
        if m &&& pt == 0 then [(Nat.bit true r,m ||| pt)] else []

private theorem choose_matching {n : Nat} (m : Fin n → Nat) (f : Fin n → Bool)
    (h : ∀ j k, j ≠ k → f j = true → f k = true → m j &&& m k = 0) :
    (bitsOf f, allPoints (List.ofFn fun j => if f j then m j else 0)) ∈
      matchingRows (List.ofFn m) := by
  induction n with
  | zero => simp [bitsOf,allPoints,matchingRows]
  | succ n ih =>
    let m' : Fin n → Nat := fun j => m j.succ
    let f' : Fin n → Bool := fun j => f j.succ
    let pt := allPoints (List.ofFn fun j => if f' j then m' j else 0)
    have hi : (bitsOf f',pt) ∈ matchingRows (List.ofFn m') :=
      ih m' f' fun j k hne => h j.succ k.succ (fun he => hne (Fin.succ_injective _ he))
    rw [List.ofFn_succ]
    unfold matchingRows
    apply List.mem_flatMap.mpr
    refine ⟨(bitsOf f',pt),hi,?_⟩
    have hb : bitsOf f = Nat.bit (f 0) (bitsOf f') := by simp [bitsOf,List.ofFn_succ,f']
    have hp : allPoints (List.ofFn fun j => if f j then m j else 0) =
        (if f 0 then m 0 else 0) ||| pt := by simp only [List.ofFn_succ,allPoints,List.foldr_cons,pt,f',m']
    rw [hb,hp]
    by_cases h0 : f 0 = true
    · have hz : m 0 &&& pt = 0 := by
        apply Nat.eq_of_testBit_eq
        intro v
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hv : pt.testBit v = true
        · obtain ⟨a,ha,hab⟩ := (fold_or_bit _ _).mp hv
          obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
          by_cases hj : f' j = true
          · simp only [hj,if_true,m'] at hab
            have hh := congrArg (fun x : Nat => x.testBit v)
              (h 0 j.succ (Fin.succ_ne_zero j).symm h0 hj)
            rw [Nat.testBit_and,hab,Bool.and_true,Nat.zero_testBit] at hh
            simp [hv,hh]
          · simp [hj] at hab
        · simp [Bool.eq_false_iff.mpr hv]
      simp [h0,hz]
    · have h0' := Bool.eq_false_iff.mpr h0
      simp [h0']

private theorem attach_outerbit (p : Prof) (j : Line p) (a : Fin 5) (x : Point) (hx : x ∈ outer) :
    x ∈ decode12 (attachFrame (bare p j) a) ↔ x ∈ decode12 (bare p j) := by
  have hx5 : 5 ≤ x.val := (mem_filter.mp hx).2
  simp only [decode12,mem_filter,mem_univ,true_and]
  rw [attach_otherbit _ _ _ _ (by omega)]

private theorem rows_match {p : Prof} {l : Labels p} (h : Valid (words p l)) (f : Side) :
    (rowCode p l f, rowPoints p (rowCode p l f)) ∈ matchingRows (bareList p) := by
  rw [← bare_ofFn p]
  have hp : rowPoints p (rowCode p l f) =
      allPoints (List.ofFn fun j : Line p => if l j == sideLabel f then bare p j else 0) := by
    unfold rowPoints allPoints
    congr 1
    congr 1
    funext j
    simp only [rowCode,bitsOf_spec,dif_pos j.isLt]
  rw [hp]
  apply choose_matching
  intro j k hne hj hk
  apply Nat.eq_of_testBit_eq
  intro v
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_contra he
  have hab : (bare p j).testBit v = true ∧ (bare p k).testBit v = true :=
    Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false he)
  have hv5 : 5 ≤ v := by
    by_contra! hv
    rw [bare_test_left p j v hv] at hab
    cases hab.1
  have hv12 : v < 12 := by
    by_contra! hv
    have hz := Nat.testBit_lt_two_pow (((bare_spec p).1 j).1.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hv))
    rw [hz] at hab
    cases hab.1
  let x : Point := ⟨v,hv12⟩
  have hx : x ∈ outer := mem_filter.mpr ⟨mem_univ _,hv5⟩
  let A := decode12 (attachFrame (bare p j) (l j))
  let B := decode12 (attachFrame (bare p k) (l k))
  have hm : A ∈ stateAt p l := mem_stateAt.mpr ⟨j,rfl⟩
  have hn : B ∈ stateAt p l := mem_stateAt.mpr ⟨k,rfl⟩
  have hAB : A ≠ B := fun he => hne (attach_word_inj p l
    (by simpa only [encode12_decode12 (word_bound p j (l j)),
      encode12_decode12 (word_bound p k (l k))] using (show encode12 (decode12 (attachFrame (bare p j) (l j))) =
      encode12 (decode12 (attachFrame (bare p k) (l k))) from congrArg encode12 he)))
  have H := (space_of_valid (words_bound p l) h).2.1 A hm B hn hAB
  have hfM : sidePoint f ∈ A ∩ B := by
    apply mem_inter.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,(attach_sidebit p j (l j) f).trans hj⟩,
      mem_filter.mpr ⟨mem_univ _,(attach_sidebit p k (l k) f).trans hk⟩⟩
  have hxM : x ∈ A ∩ B := by
    apply mem_inter.mpr
    exact ⟨(attach_outerbit p j (l j) x hx).mpr (mem_filter.mpr ⟨mem_univ _,hab.1⟩),
      (attach_outerbit p k (l k) x hx).mpr (mem_filter.mpr ⟨mem_univ _,hab.2⟩)⟩
  have hfx : sidePoint f ≠ x := by
    intro e
    have he := congrArg Fin.val e
    change f.val = v at he
    have := f.isLt
    omega
  have hsub : ({sidePoint f,x} : Block) ⊆ A ∩ B := by simp [insert_subset_iff,hfM,hxM]
  have hle := card_le_card hsub
  rw [card_pair hfx] at hle
  omega

private theorem rows_separate {p : Prof} (l : Labels p) (x y : Side) (h : x ≠ y) :
    rowCode p l x &&& rowCode p l y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hj : j < profLen p
  · change _ = false
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    exact h (cast_side_inj (((rowCode_bit p l x ⟨j,hj⟩).mp ha).symm.trans
      ((rowCode_bit p l y ⟨j,hj⟩).mp hb)))
  · have hz : (rowCode p l x).testBit j = false := Nat.testBit_lt_two_pow
      ((bitsOf_lt (fun k : Line p => l k == sideLabel x)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : profLen p ≤ j)))
    simp [hz]

private def triplePoints (p : Prof) : Nat :=
  ((List.finRange (profLen p)).filter (fun j => j.val < tripleCount p)).foldr
    (fun j a => bare p j ||| a) 0

private theorem triplePoints_bit (p : Prof) (v : Nat) :
    (triplePoints p).testBit v = true ↔
      ∃ j : Line p, j.val < tripleCount p ∧ (bare p j).testBit v = true := by
  unfold triplePoints
  have aux (js : List (Line p)) :
      ((js.foldr (fun j a => bare p j ||| a) 0) : Nat).testBit v = true ↔
        ∃ j ∈ js, (bare p j).testBit v = true := by
    induction js with
    | nil => simp
    | cons j js ih => simp [Nat.testBit_or, Bool.or_eq_true, ih]
  rw [aux]
  simp

private theorem support_rows {p : Prof} {l : Labels p} (hv : Valid (words p l)) :
    triplePoints p ||| rowsPointUnion p l = 4064 := by
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases hv5 : v < 5
  · have ha : (4064 : Nat).testBit v = false := by interval_cases v <;> decide
    have hb : (rowsPointUnion p l).testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨pt,hp,ht⟩ := (fold_or_bit _ _).mp he
      obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨j,_,hbit⟩ := (rowPoints_bit p _ _).mp ht
      rw [bare_test_left p j v hv5] at hbit
      cases hbit
    have hc : (triplePoints p).testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨j,_,hbit⟩ := (triplePoints_bit p v).mp he
      rw [bare_test_left p j v hv5] at hbit
      cases hbit
    simp [ha, hb, hc]
  · by_cases hv12 : v < 12
    · have ht : (4064 : Nat).testBit v = true := by interval_cases v <;> decide
      rw [ht,Nat.testBit_or,Bool.or_eq_true]
      obtain ⟨m,hm,hvbit⟩ := hv.2.2.2.2.1 v
        (List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
      obtain ⟨hm',hs⟩ := mem_filter.mp hm
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm')
      rw [attach_otherbit _ _ _ _ (by omega)] at hvbit
      by_cases hj : j.val < tripleCount p
      · left
        exact (triplePoints_bit p v).mpr ⟨j,hj,hvbit⟩
      · right
        have hl : (l j).val < 4 := by
          by_contra hn
          simp only [attachFrame, if_neg hn, (bare_spec p).1 j |>.2.2, if_neg hj] at hs
          omega
        let f : Side := ⟨(l j).val,hl⟩
        have hr := (rowCode_bit p l f j).mpr (Fin.ext rfl)
        exact (fold_or_bit _ _).mpr
          ⟨_,List.mem_ofFn.mpr ⟨f,rfl⟩,(rowPoints_bit p _ _).mpr ⟨j,hr,hvbit⟩⟩
    · have upper (m : Nat) (hm : m < 4096) : m.testBit v = false :=
        Nat.testBit_lt_two_pow (hm.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
      have hb : (rowsPointUnion p l).testBit v = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨pt,hp,ht⟩ := (fold_or_bit _ _).mp he
        obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨j,_,hbit⟩ := (rowPoints_bit p _ _).mp ht
        rw [upper _ ((bare_spec p).1 j).1] at hbit
        cases hbit
      have hc : (triplePoints p).testBit v = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨j,_,hbit⟩ := (triplePoints_bit p v).mp he
        rw [upper _ ((bare_spec p).1 j).1] at hbit
        cases hbit
      simp [hb, hc, upper 4064 (by decide)]

private def blockedColors (t : Template) (f : Side) : List (Fin 8) :=
  ((staticTags t).filter fun x => x.1.testBit f.val).map Prod.snd

private def blockedMask (t : Template) (f : Side) : Nat :=
  ((blockedColors t f).map fun c => 2^c.val).foldr (· ||| ·) 0

private def checkedBans (t : Template) : Bool :=
  (List.finRange 4).all fun f => ((t.bans >>> (8*f.val)) &&& 255) == blockedMask t f

private theorem bans_correct {t : Template} (h : checkedBans t = true) (f : Side) (c : Fin 8) :
    t.bans.testBit (8*f.val+c.val) = (blockedColors t f).contains c := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp h f (by simp))
  have hb := congrArg (fun m : Nat => m.testBit c.val) he
  rw [Nat.testBit_and,Nat.testBit_shiftRight] at hb
  have h8 : ∀ j : Fin 8, (255 : Nat).testBit j.val = true := by decide +kernel
  rw [h8,Bool.and_true] at hb
  rw [hb]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  unfold blockedMask
  rw [fold_or_bit]
  constructor
  · rintro ⟨m,hm,hm'⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have ht : j.val = c.val := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hm'
    exact (Fin.ext ht : j = c) ▸ hj
  · intro hc
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp⟩

private theorem and_seven_eq_mod (n : Nat) : n &&& 7 = n % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 3

private def colorMaskOK (cols bans8 : Nat) : List Nat → Bool
  | [] => true
  | j :: js =>
    let c := (cols >>> (3 * j)) &&& 7
    if bans8.testBit c then false else colorMaskOK cols (bans8 ||| (1 <<< c)) js

private theorem colorMaskOK_sound (cols bans8 : Nat) (js : List Nat)
    (h : colorMaskOK cols bans8 js = true) :
    (js.map (pickColor cols)).Nodup ∧ ∀ j ∈ js, bans8.testBit (pickColor cols j).val = false := by
  induction js generalizing bans8 with
  | nil => simp
  | cons j js ih =>
    simp only [colorMaskOK] at h
    have hc : ((cols >>> (3 * j)) &&& 7) = (pickColor cols j).val := by
      simp [pickColor, and_seven_eq_mod]
    rw [hc] at h
    split at h
    · cases h
    next hnot =>
      have hfalse : bans8.testBit (pickColor cols j).val = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨hnd, hall⟩ := ih _ h
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hmem
        obtain ⟨k, hk, heq⟩ := List.mem_map.mp hmem
        have hk0 := hall k hk
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, heq] at hk0
        simp at hk0
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hfalse
        · have hk0 := hall k hk
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hk0
          exact hk0.1

private def bitListAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, i, r =>
    if r == 0 then [] else
      if r &&& 1 == 1 then i :: bitListAux k (i + 1) (r >>> 1)
      else bitListAux k (i + 1) (r >>> 1)

private theorem mem_bitListAux (k i r x : Nat) :
    x ∈ bitListAux k i r ↔ ∃ d < k, r.testBit d = true ∧ i + d = x := by
  induction k generalizing i r with
  | zero => simp [bitListAux]
  | succ k ih =>
    unfold bitListAux
    by_cases hr : r = 0
    · subst hr; simp
    · have hr' : (r == 0) = false := beq_false_of_ne hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      have hbit0 : (r &&& 1 == 1) = r.testBit 0 := by
        simp [Nat.testBit, Nat.shiftRight_zero]
      rw [hbit0]
      cases h0 : r.testBit 0
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨d, hd, htd, hx⟩
          exact ⟨d + 1, Nat.succ_lt_succ hd, by rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d] at htd, by omega⟩
        · rintro ⟨d, hd, htd, hx⟩
          cases d with
          | zero => rw [h0] at htd; cases htd
          | succ d => exact ⟨d, Nat.lt_of_succ_lt_succ hd, by rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d], by omega⟩
      · simp only [↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨d, hd, htd, hx⟩)
          · exact ⟨0, Nat.zero_lt_succ k, h0, by omega⟩
          · exact ⟨d + 1, Nat.succ_lt_succ hd, by rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d] at htd, by omega⟩
        · rintro ⟨d, hd, htd, hx⟩
          cases d with
          | zero => left; omega
          | succ d => right; exact ⟨d, Nat.lt_of_succ_lt_succ hd, by rwa [Nat.testBit_shiftRight, Nat.add_comm 1 d], by omega⟩

private def le4Mask : Nat := 0x117177f177f7fff177f7fff7fffffff

private theorem le4Mask_spec (m : Fin 128) :
    le4Mask.testBit m.val = true → ((List.finRange 7).filter (fun y : Right => m.val.testBit y.val)).length ≤ 4 := by
  revert m
  decide +kernel

private def fastSide (t : Template) (f : Side) (bits : List Nat) (missMask : Nat) : Bool :=
  colorMaskOK t.colors ((t.bans >>> (8 * f.val)) &&& 255) bits &&
    le4Mask.testBit (missMask &&& (127 ^^^ ((t.edges >>> (7 * f.val)) &&& 127)))

private theorem fastSide_sound {p : Prof} {t : Template} {f : Side} {r : Nat}
    (hc : coneOK p t = true) (hb : checkedBans t = true)
    (h : fastSide t f (bitListAux 15 0 r) (127 ^^^ ((rowPoints p r >>> 5) &&& 127)) = true) :
    sideOK p t f r = true := by
  simp only [fastSide, Bool.and_eq_true] at h
  obtain ⟨hcm, hle⟩ := h
  obtain ⟨hnd, hd⟩ := colorMaskOK_sound t.colors ((t.bans >>> (8 * f.val)) &&& 255) (bitListAux 15 0 r) hcm
  let missMask := 127 ^^^ ((rowPoints p r >>> 5) &&& 127)
  let edgeMask := 127 ^^^ ((t.edges >>> (7 * f.val)) &&& 127)
  let m := missMask &&& edgeMask
  have h127 : ∀ y : Right, (127 : Nat).testBit y.val = true := by decide +kernel
  have he_lt : edgeMask < 128 := by
    have h1 : (127 : Nat) < 2 ^ 7 := by decide
    have h2 : ((t.edges >>> (7 * f.val)) &&& 127) < 2 ^ 7 := by
      have := @Nat.and_le_right (t.edges >>> (7 * f.val)) 127
      omega
    exact Nat.xor_lt_two_pow h1 h2
  have hm_lt : m < 128 := by
    have := @Nat.and_le_right missMask edgeMask
    omega
  have hmiss_eq : missLeft t (sideLabel f) (rowPoints p r) =
      (List.finRange 7).filter (fun y : Right => m.testBit y.val) := by
    unfold missLeft
    congr 1
    funext y
    have hmy : m.testBit y.val = !(edgeAt t (sideLabel f) y || (rowPoints p r).testBit (y.val + 5)) := by
      simp only [m, missMask, edgeMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        h127 y, Bool.and_true, edgeAt, sideLabel, Fin.val_castLE, Nat.add_comm 5 y.val]
      cases (t.edges.testBit (7 * f.val + y.val)) <;> cases ((rowPoints p r).testBit (y.val + 5)) <;> rfl
    exact hmy.symm
  have hl : (missLeft t (sideLabel f) (rowPoints p r)).length ≤ 4 := by
    rw [hmiss_eq]
    exact le4Mask_spec ⟨m, hm_lt⟩ hle
  refine Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true hl⟩
  apply decide_eq_true
  apply List.nodup_append'.mpr
  let js := (List.finRange (profLen p)).filter (fun j : Line p => r.testBit j.val)
  have memBits (j : Line p) (hj : j ∈ js) : j.val ∈ bitListAux 15 0 r := by
    rw [mem_bitListAux]
    exact ⟨j.val, by have := j.isLt; have := profLen_le p; omega, (List.mem_filter.mp hj).2, by omega⟩
  have h0 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 f.val
    (List.mem_range.mpr (by have := f.isLt; omega))
  have h1 := of_decide_eq_true h0
  simp only [tags, List.filter_append, List.map_append] at h1
  refine ⟨(List.nodup_append'.mp h1).1, ?_, ?_⟩
  · exact ((List.nodup_finRange (profLen p)).filter _).map_on (fun j hj k hk e =>
      Fin.ext (List.inj_on_of_nodup_map hnd (memBits j hj) (memBits k hk) e))
  · intro c hf hc'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc'
    have he := bans_correct hb f (pickColor t.colors j.val)
    have h8 : ∀ k : Fin 8, (255 : Nat).testBit k.val = true := by decide +kernel
    have hav := hd j.val (memBits j hj)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h8 (pickColor t.colors j.val), Bool.and_true] at hav
    have hh : (blockedColors t f).contains (pickColor t.colors j.val) = true := List.contains_iff_mem.mpr hf
    rw [he,hh] at hav
    cases hav

private def spreadTag (x : Tag) : Nat := x.1 <<< (12*x.2.val)

private def fastCone (p : Prof) (t : Template) : Bool :=
  pairwiseDisjoint ((tags p t (coneLabel p)).map spreadTag) 0 &&
    (missLeft t 4 0).length ≤ 4

private theorem spread_bit (x : Tag) (v : Nat) (hv : x.1.testBit v = true) :
    (spreadTag x).testBit (12*x.2.val+v) = true := by
  rw [spreadTag,Nat.testBit_shiftLeft]
  simp [hv,show 12*x.2.val ≤ 12*x.2.val+v by omega]

private theorem fastCone_sound {p : Prof} {t : Template} (h : fastCone p t = true) :
    coneOK p t = true := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hd := (disjoint_of_check _ _ h1).2
  rw [List.pairwise_map] at hd
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr fun v _ => ?_,h2⟩
  apply decide_eq_true
  rw [List.Nodup,List.pairwise_map]
  have hf := hd.filter (fun t => t.1.testBit v)
  refine hf.imp_of_mem fun {a c} ha hc hd => ?_
  intro e
  have he := congrArg (fun n : Nat => n.testBit (12*a.2.val+v)) hd
  rw [Nat.testBit_and,Nat.zero_testBit,
    spread_bit _ _ (List.mem_filter.mp ha).2] at he
  have hc' := spread_bit c v (List.mem_filter.mp hc).2
  rw [← e] at hc'
  rw [hc'] at he
  cases he

private theorem find_bit {n : Nat} (h : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra! H
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Bool.eq_false_iff.mpr (H i)]

private def attendAll (t : Template) : Bool :=
  (t.edges &&& 270549121 != 0) &&
  (t.edges &&& 541098242 != 0) &&
  (t.edges &&& 1082196484 != 0) &&
  (t.edges &&& 2164392968 != 0) &&
  (t.edges &&& 4328785936 != 0) &&
  (t.edges &&& 8657571872 != 0) &&
  (t.edges &&& 17315143744 != 0)

private theorem attendBit_sound (y : Right) (b : Fin 35) :
    (270549121 <<< y.val).testBit b.val = true → ∃ x : Left, b.val = 7 * x.val + y.val := by
  revert y b
  decide +kernel

private theorem attendMask_sound (t : Template) (y : Right)
    (h : (t.edges &&& (270549121 <<< y.val)) ≠ 0) : attend t y = true := by
  obtain ⟨b, hb⟩ := find_bit h
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  have hlt : b < 35 := by
    by_contra! hge
    have hm : 270549121 <<< y.val < 2 ^ 35 := by fin_cases y <;> decide
    have hz := Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hz] at hb
    cases hb.2
  obtain ⟨x, hx⟩ := attendBit_sound y ⟨b, hlt⟩ hb.2
  exact List.any_eq_true.mpr ⟨x, by simp, by simp only [edgeAt, ← hx]; exact hb.1⟩

private theorem attendAll_sound (t : Template) (h : attendAll t = true) (pt : Nat) :
    rightOK t pt = true := by
  simp only [attendAll, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine List.all_eq_true.mpr fun y _ => ?_
  have ha : attend t y = true := by
    fin_cases y
    · exact attendMask_sound t 0 h0
    · exact attendMask_sound t 1 h1
    · exact attendMask_sound t 2 h2
    · exact attendMask_sound t 3 h3
    · exact attendMask_sound t 4 h4
    · exact attendMask_sound t 5 h5
    · exact attendMask_sound t 6 h6
  simp [ha]

private theorem rightOK_full (t : Template) : rightOK t 4064 = true := by
  have H : ∀ j : Right, (4064 : Nat).testBit (j.val + 5) = true := by decide +kernel
  exact List.all_eq_true.mpr fun y _ => by simp [H y]

private def maskList {A : Type} (xs : List A) (p : A → Bool) : Nat :=
  (xs.map p).foldr Nat.bit 0

private theorem maskList_bit {A : Type} (xs : List A) (p : A → Bool) (i : Nat) :
    (maskList xs p).testBit i = xs[i]?.any p := by
  induction xs generalizing i with
  | nil => simp [maskList]
  | cons a xs ih =>
    cases i with
    | zero => simp [maskList]
    | succ i => simpa [maskList,Nat.testBit_bit_succ] using ih i

private inductive Packs where
  | leaf (ts : List Template)
  | branch (n : Nat) (l r : Packs)

private def Packs.get (xs : Packs) (i : Nat) : Template :=
  match xs with
  | .leaf ts => ts[i]?.getD ⟨0, 0, 0, 0⟩
  | .branch n l r => if i < n then l.get i else r.get (i-n)

private structure RowInfo where
  code : Nat
  points : Nat
  upper : Nat
  bad : Nat
  fixed : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat

private abbrev Action := Nat × Nat

private structure Data where
  triplePts : Nat
  actions : List Action
  rs : List RowInfo
  pcs : Packs
  num : Nat
  attNum : Nat

private def rowMeta (p : Prof) (d : Data) (r : RowInfo) : Bool :=
  let ms := d.actions.map (fun a => moveCode p a.2 r.code)
  (r.points == rowPoints p r.code) &&
  (r.upper == ms.foldl max r.code) &&
  (r.bad == maskList ms (fun m => r.code < m)) &&
  (r.fixed == maskList ms (fun m => m == r.code))

private def rowsCover (p : Prof) (d : Data) : Bool :=
  (matchingRows (bareList p)).all fun rp =>
    d.rs.any fun r => r.code == rp.1 && r.points == rp.2

private def isSorted : List RowInfo → Bool
  | [] => true
  | [_] => true
  | a :: b :: rs => a.code ≤ b.code && isSorted (b :: rs)

private theorem isSorted_pairwise (rs : List RowInfo) (h : isSorted rs = true) :
    rs.Pairwise (fun r s => r.code ≤ s.code) := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp := ih h.2
      refine List.pairwise_cons.mpr ⟨fun s hs => ?_, hp⟩
      rcases List.mem_cons.mp hs with rfl | ht
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hp).1 s ht)

private def shapeOK (p : Prof) (d : Data) : Bool :=
  (d.triplePts == triplePoints p) &&
  (d.actions.all (fun a => checkAction p a.1 a.2)) &&
  rowsCover p d &&
  d.rs.all (rowMeta p d)

private def seedValid (p : Prof) (d : Data) (start len : Nat) : Bool :=
  (List.range' start len).all fun i => let t := d.pcs.get i
    fastCone p t && checkedBans t && (!(i < d.attNum) || attendAll t)

private def scanMask (check : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, n, offset => if n.testBit 0 then check offset else true
  | depth + 1, n, offset =>
    if n == 0 then true else
      let chunk := 2 ^ depth
      scanMask check depth (n &&& (2 ^ chunk - 1)) offset &&
      scanMask check depth (n >>> chunk) (offset + chunk)

private theorem ones_bit (n i : Nat) (h : i < n) :
    (2 ^ n - 1).testBit i = true :=
  (Nat.testBit_two_pow_sub_one n i).trans (decide_eq_true h)

private theorem scan_sound (check : Nat → Bool) (depth n offset i : Nat)
    (h : scanMask check depth n offset = true)
    (hi : i < 2 ^ depth) (hb : n.testBit i = true) :
    check (offset + i) = true := by
  induction depth generalizing n offset i with
  | zero =>
    have h0 : i = 0 := by simp at hi; omega
    subst i
    simpa [scanMask, hb] using h
  | succ depth ih =>
    have hn : n ≠ 0 := by intro he; subst n; simp at hb
    simp only [scanMask, beq_iff_eq, if_neg hn, Bool.and_eq_true] at h
    by_cases hi' : i < 2 ^ depth
    · exact ih _ _ _ h.1 hi' (by rw [Nat.testBit_and, hb, ones_bit _ _ hi']; rfl)
    · have hge : 2 ^ depth ≤ i := Nat.le_of_not_gt hi'
      have hlt : i - 2 ^ depth < 2 ^ depth := by
        rw [pow_succ] at hi
        omega
      have hshift : (n >>> (2 ^ depth)).testBit (i - 2 ^ depth) = true := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
        exact hb
      have H := ih _ _ _ h.2 hlt hshift
      rwa [Nat.add_assoc, Nat.add_sub_of_le hge] at H

private def maskValid (d : Data) (n : Nat) (f : Template → Bool) : Bool :=
  n < 2 ^ 256 && scanMask (fun i => i < d.num && f (d.pcs.get i)) 8 n 0

private theorem maskValid_sound {d : Data} {n : Nat} {f : Template → Bool}
    (h : maskValid d n f = true) {i : Nat} (hi : n.testBit i = true) :
    i < d.num ∧ f (d.pcs.get i) = true := by
  obtain ⟨hb, hscan⟩ := Bool.and_eq_true_iff.mp h
  have hlt : i < 256 := by
    by_contra! hge
    have hz := Nat.testBit_lt_two_pow ((of_decide_eq_true hb : n < 2 ^ 256).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hz] at hi
    cases hi
  have h' := scan_sound _ 8 n 0 i hscan hlt hi
  simpa only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] using h'

private def rowValid (d : Data) (r : RowInfo) : Bool :=
  let bits := bitListAux 15 0 r.code
  let missMask := 127 ^^^ ((r.points >>> 5) &&& 127)
  maskValid d r.m0 (fun t => fastSide t 0 bits missMask) &&
  maskValid d r.m1 (fun t => fastSide t 1 bits missMask) &&
  maskValid d r.m2 (fun t => fastSide t 2 bits missMask) &&
  maskValid d r.m3 (fun t => fastSide t 3 bits missMask)

private def step3Direct (c0 c2 s2 g2 tpPt2 k2 : Nat) : List RowInfo → Bool
  | [] => true
  | r3 :: rs =>
    if r3.code ≤ c2 then
      if (k2 &&& r3.m3) != 0 then step3Direct c0 c2 s2 g2 tpPt2 k2 rs
      else if (r3.code &&& s2 == 0) && r3.upper ≤ c0 && (r3.bad &&& g2 == 0) && ((tpPt2 ||| r3.points) == 4064) then false
      else step3Direct c0 c2 s2 g2 tpPt2 k2 rs
    else true

private theorem step3Direct_sound (c0 c2 s2 g2 tpPt2 k2 : Nat) (rs : List RowInfo)
    (hsort : rs.Pairwise (fun r s => r.code ≤ s.code))
    (ha : step3Direct c0 c2 s2 g2 tpPt2 k2 rs = true)
    (r3 : RowInfo) (hr : r3 ∈ rs) (hc2 : r3.code ≤ c2)
    (hdisj : r3.code &&& s2 = 0) (hup : r3.upper ≤ c0) (hbad : r3.bad &&& g2 = 0)
    (hcov : tpPt2 ||| r3.points = 4064) :
    (k2 &&& r3.m3) ≠ 0 := by
  induction rs with
  | nil => simp at hr
  | cons s rest ih =>
    have hp := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hr with rfl | hm
    · unfold step3Direct at ha
      rw [if_pos hc2] at ha
      by_cases hnz : (k2 &&& r3.m3) ≠ 0
      · exact hnz
      · push Not at hnz
        simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hdisj, hup, hbad, hcov, beq_self_eq_true, decide_true, Bool.and_true] at ha
    · have hs : s.code ≤ c2 := (hp.1 r3 hm).trans hc2
      unfold step3Direct at ha
      rw [if_pos hs] at ha
      split at ha
      · exact ih hp.2 ha hm
      · split at ha
        · cases ha
        · exact ih hp.2 ha hm

private def step3DirectFlex (attMask c0 c2 s2 g2 pt2 tpPt2 k2 : Nat) : List RowInfo → Bool
  | [] => true
  | r3 :: rs =>
    if r3.code ≤ c2 then
      let m := k2 &&& r3.m3
      if (m &&& attMask) != 0 then step3DirectFlex attMask c0 c2 s2 g2 pt2 tpPt2 k2 rs
      else if (r3.code &&& s2 == 0) && r3.upper ≤ c0 && (r3.bad &&& g2 == 0) && ((tpPt2 ||| r3.points) == 4064) then
        if ((pt2 ||| r3.points) == 4064) && (m != 0) then step3DirectFlex attMask c0 c2 s2 g2 pt2 tpPt2 k2 rs
        else false
      else step3DirectFlex attMask c0 c2 s2 g2 pt2 tpPt2 k2 rs
    else true

private theorem step3DirectFlex_sound (attMask c0 c2 s2 g2 pt2 tpPt2 k2 : Nat) (rs : List RowInfo)
    (hsort : rs.Pairwise (fun r s => r.code ≤ s.code))
    (ha : step3DirectFlex attMask c0 c2 s2 g2 pt2 tpPt2 k2 rs = true)
    (r3 : RowInfo) (hr : r3 ∈ rs) (hc2 : r3.code ≤ c2)
    (hdisj : r3.code &&& s2 = 0) (hup : r3.upper ≤ c0) (hbad : r3.bad &&& g2 = 0)
    (hcov : tpPt2 ||| r3.points = 4064) :
    ((k2 &&& r3.m3) &&& attMask) ≠ 0 ∨ (pt2 ||| r3.points = 4064 ∧ (k2 &&& r3.m3) ≠ 0) := by
  induction rs with
  | nil => simp at hr
  | cons s rest ih =>
    have hp := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hr with rfl | hm
    · unfold step3DirectFlex at ha
      rw [if_pos hc2] at ha
      dsimp only at ha
      by_cases hnz : ((k2 &&& r3.m3) &&& attMask) ≠ 0
      · exact Or.inl hnz
      · push Not at hnz
        simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hdisj, hup, hbad, hcov, beq_self_eq_true, decide_true, Bool.and_true] at ha
        split at ha
        next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
          exact Or.inr hcond
        next => cases ha
    · have hs : s.code ≤ c2 := (hp.1 r3 hm).trans hc2
      unfold step3DirectFlex at ha
      rw [if_pos hs] at ha
      dsimp only at ha
      split at ha
      · exact ih hp.2 ha hm
      · split at ha
        · split at ha
          · exact ih hp.2 ha hm
          · cases ha
        · exact ih hp.2 ha hm

private def step2Direct (d : Data) (allAtt : Bool) (attMask c0 c1 s1 g1 pt1 k1 : Nat) : List RowInfo → Bool
  | [] => true
  | r2 :: rs =>
    if r2.code ≤ c1 then
      (if (r2.code &&& s1 == 0) && r2.upper ≤ c0 && (r2.bad &&& g1 == 0) then
        let pt2 := pt1 ||| r2.points
        if allAtt then
          step3Direct c0 r2.code (s1 ||| r2.code) (g1 &&& r2.fixed) (d.triplePts ||| pt2) (k1 &&& r2.m2) d.rs
        else
          step3DirectFlex attMask c0 r2.code (s1 ||| r2.code) (g1 &&& r2.fixed) pt2 (d.triplePts ||| pt2) (k1 &&& r2.m2) d.rs
      else true) &&
      step2Direct d allAtt attMask c0 c1 s1 g1 pt1 k1 rs
    else true

private theorem step2Direct_sound (d : Data) (allAtt : Bool) (attMask c0 c1 s1 g1 pt1 k1 : Nat)
    (rs : List RowInfo) (hsort : rs.Pairwise (fun r s => r.code ≤ s.code))
    (ha : step2Direct d allAtt attMask c0 c1 s1 g1 pt1 k1 rs = true)
    (r2 : RowInfo) (hr : r2 ∈ rs) (hc1 : r2.code ≤ c1)
    (hdisj : r2.code &&& s1 = 0) (hup : r2.upper ≤ c0) (hbad : r2.bad &&& g1 = 0) :
    (if allAtt then
      step3Direct c0 r2.code (s1 ||| r2.code) (g1 &&& r2.fixed) (d.triplePts ||| (pt1 ||| r2.points)) (k1 &&& r2.m2) d.rs
    else
      step3DirectFlex attMask c0 r2.code (s1 ||| r2.code) (g1 &&& r2.fixed) (pt1 ||| r2.points) (d.triplePts ||| (pt1 ||| r2.points)) (k1 &&& r2.m2) d.rs) = true := by
  induction rs with
  | nil => simp at hr
  | cons s rest ih =>
    have hp := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hr with rfl | hm
    · unfold step2Direct at ha
      rw [if_pos hc1, Bool.and_eq_true] at ha
      simpa only [hdisj, hup, hbad, beq_self_eq_true, decide_true, Bool.and_true, ↓reduceIte] using ha.1
    · have hs : s.code ≤ c1 := (hp.1 r2 hm).trans hc1
      unfold step2Direct at ha
      rw [if_pos hs, Bool.and_eq_true] at ha
      exact ih hp.2 ha.2 hm

private def step1Loop (d : Data) (allAtt : Bool) (attMask : Nat) (r0 : RowInfo) : List RowInfo → Bool
  | [] => true
  | r1 :: rs =>
    if r1.code ≤ r0.code then
      (if (r1.code &&& r0.code == 0) && r1.upper ≤ r0.code && (r1.bad &&& r0.fixed == 0) then
        step2Direct d allAtt attMask r0.code r1.code (r0.code ||| r1.code) (r0.fixed &&& r1.fixed) (r0.points ||| r1.points) (r0.m0 &&& r1.m1) d.rs
      else true) &&
      step1Loop d allAtt attMask r0 rs
    else true

private theorem step1Loop_sound (d : Data) (allAtt : Bool) (attMask : Nat) (r0 : RowInfo)
    (rs : List RowInfo) (hsort : rs.Pairwise (fun r s => r.code ≤ s.code))
    (ha : step1Loop d allAtt attMask r0 rs = true)
    (r1 : RowInfo) (hr : r1 ∈ rs) (hc0 : r1.code ≤ r0.code)
    (hdisj : r1.code &&& r0.code = 0) (hup : r1.upper ≤ r0.code) (hbad : r1.bad &&& r0.fixed = 0) :
    step2Direct d allAtt attMask r0.code r1.code (r0.code ||| r1.code) (r0.fixed &&& r1.fixed) (r0.points ||| r1.points) (r0.m0 &&& r1.m1) d.rs = true := by
  induction rs with
  | nil => simp at hr
  | cons s rest ih =>
    have hp := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hr with rfl | hm
    · unfold step1Loop at ha
      rw [if_pos hc0, Bool.and_eq_true] at ha
      simpa only [hdisj, hup, hbad, beq_self_eq_true, decide_true, Bool.and_true, ↓reduceIte] using ha.1
    · have hs : s.code ≤ r0.code := (hp.1 r1 hm).trans hc0
      unfold step1Loop at ha
      rw [if_pos hs, Bool.and_eq_true] at ha
      exact ih hp.2 ha.2 hm

private def step1 (d : Data) (r0 : RowInfo) : Bool :=
  if r0.upper ≤ r0.code then
    let allAtt := d.attNum == d.num
    let attMask := if allAtt then 0 else 2 ^ d.attNum - 1
    step1Loop d allAtt attMask r0 d.rs
  else true

private theorem fold_max_le (xs : List Nat) (a m : Nat) (h : a ≤ m)
    (hx : ∀ x ∈ xs, x ≤ m) : xs.foldl max a ≤ m := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    exact ih (max a x) (max_le h (hx x List.mem_cons_self)) (fun x h => hx x (List.mem_cons_of_mem _ h))

private theorem canonical_pass {p : Prof} {d : Data} {l : Labels p} (hn : Maximal p l)
    (ha : ∀ a ∈ d.actions, checkAction p a.1 a.2 = true)
    (f : Side) (r : RowInfo) (hr : r.code = rowCode p l f)
    (hmeta : rowMeta p d r = true) (active : Nat)
    (hprev : ∀ i, active.testBit i = true →
      ∃ a, d.actions[i]? = some a ∧
        ∀ g : Side, g.val < f.val → moveCode p a.2 (rowCode p l g) = rowCode p l g) :
    r.upper ≤ rowCode p l 0 ∧ r.bad &&& active = 0 := by
  simp only [rowMeta, Bool.and_eq_true, beq_iff_eq] at hmeta
  refine ⟨?_,?_⟩
  · rw [hmeta.1.1.2,hr]
    apply fold_max_le
    · by_cases h : f = 0
      · simp [h]
      · exact rows_sorted hn 0 f (by have : f.val ≠ 0 := fun hf => h (Fin.ext hf); omega)
    · intro x hx
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hx
      exact rows_upper hn a.1 a.2 (ha a hm) f
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit,hmeta.1.2,maskList_bit,hr]
    by_cases h : active.testBit i = true
    · obtain ⟨a,hi,hpre⟩ := hprev i h
      have hle := rows_canonical hn a.1 a.2 (ha a (List.mem_of_getElem? hi)) f hpre
      simp [h, List.getElem?_map, hi, not_lt.mpr hle]
    · simp [Bool.eq_false_iff.mpr h]

private theorem fixed_evidence {p : Prof} {d : Data} {r : RowInfo}
    (hmeta : rowMeta p d r = true) {i : Nat} (hi : r.fixed.testBit i = true) :
    ∃ a, d.actions[i]? = some a ∧ moveCode p a.2 r.code = r.code := by
  simp only [rowMeta, Bool.and_eq_true, beq_iff_eq] at hmeta
  rw [hmeta.2,maskList_bit] at hi
  cases he : d.actions[i]? with
  | none => simp [List.getElem?_map, he] at hi
  | some a => exact ⟨a,rfl,by simpa [List.getElem?_map, he] using hi⟩

private theorem step_sound {p : Prof} {d : Data} {l : Labels p}
    (hv : Valid (words p l)) (hn : Maximal p l)
    (hshape : shapeOK p d = true) (hsort_b : isSorted d.rs = true)
    (hseed : ∀ i < d.num, coneOK p (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true ∧
      (i < d.attNum → attendAll (d.pcs.get i) = true))
    (hrow : ∀ r ∈ d.rs, rowValid d r = true)
    (hs : ∀ r ∈ d.rs, step1 d r = true) :
    ∃ cs, checkColors (words p l) cs = true := by
  have hsort := isSorted_pairwise d.rs hsort_b
  have shape : ((d.triplePts == triplePoints p) = true ∧ d.actions.all (fun a => checkAction p a.1 a.2) = true ∧ rowsCover p d = true) ∧
      d.rs.all (rowMeta p d) = true := by
    simpa only [shapeOK,Bool.and_eq_true,and_assoc] using hshape
  have htp : d.triplePts = triplePoints p := beq_iff_eq.mp shape.1.1
  have ha := List.all_eq_true.mp shape.1.2.1
  have hm := List.all_eq_true.mp shape.2
  have findRow (f : Side) : ∃ r ∈ d.rs, r.code = rowCode p l f ∧ r.points = rowPoints p (rowCode p l f) := by
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp shape.1.2.2 _ (rows_match hv f))
    exact ⟨r,hr,by simpa only [Bool.and_eq_true,beq_iff_eq] using he⟩
  obtain ⟨r0,h0,e0,p0⟩ := findRow 0
  obtain ⟨r1,h1,e1,p1⟩ := findRow 1
  obtain ⟨r2,h2,e2,p2⟩ := findRow 2
  obtain ⟨r3,h3,e3,p3⟩ := findRow 3
  have H0 := hm r0 h0
  have H1 := hm r1 h1
  have H2 := hm r2 h2
  have H3 := hm r3 h3
  have top : r0.upper ≤ r0.code := by
    rw [e0]
    exact (canonical_pass hn ha 0 r0 e0 H0 0 (by simp)).1
  have cpass1 := canonical_pass hn ha 1 r1 e1 H1 r0.fixed (fun i hi => by
    obtain ⟨a,hget,hf⟩ := fixed_evidence H0 hi
    refine ⟨a,hget,fun g hg => ?_⟩
    have he : g = 0 := Fin.ext (by omega)
    simpa only [he,e0] using hf)
  have h10 : r1.code ≤ r0.code := by rw [e1,e0]; exact rows_sorted hn 0 1 (by decide)
  have hd1 : r1.code &&& r0.code = 0 := by rw [e1,e0]; exact rows_separate l 1 0 (by decide)
  have hu1 : r1.upper ≤ r0.code := by rw [e0]; exact cpass1.1
  have hb1 : r1.bad &&& r0.fixed = 0 := cpass1.2
  have cpass2 := canonical_pass hn ha 2 r2 e2 H2 (r0.fixed &&& r1.fixed) (fun i hi => by
    rw [Nat.testBit_and] at hi
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hi
    obtain ⟨a,hget,ha⟩ := fixed_evidence H0 h₀
    obtain ⟨c,hget',hc⟩ := fixed_evidence H1 h₁
    rw [hget] at hget'
    have heq := Option.some.inj hget'
    subst c
    refine ⟨a,hget,fun g hg => ?_⟩
    have he : g = 0 ∨ g = 1 := by
      have had : g.val = 0 ∨ g.val = 1 := by omega
      exact had.imp (fun he => Fin.ext he) (fun he => Fin.ext he)
    rcases he with rfl | rfl
    · simpa only [e0] using ha
    · simpa only [e1] using hc)
  have h21 : r2.code ≤ r1.code := by rw [e2,e1]; exact rows_sorted hn 1 2 (by decide)
  have hd2 : r2.code &&& (r0.code ||| r1.code) = 0 := by
    rw [e2,e0,e1,Nat.and_or_distrib_left,rows_separate l 2 0 (by decide),rows_separate l 2 1 (by decide)]; rfl
  have hu2 : r2.upper ≤ r0.code := by rw [e0]; exact cpass2.1
  have hb2 : r2.bad &&& (r0.fixed &&& r1.fixed) = 0 := cpass2.2
  have cpass3 := canonical_pass hn ha 3 r3 e3 H3 (r0.fixed &&& r1.fixed &&& r2.fixed) (fun i hi => by
    simp only [Nat.testBit_and,Bool.and_eq_true] at hi
    obtain ⟨a,hget,ha⟩ := fixed_evidence H0 hi.1.1
    obtain ⟨c,hget',hc⟩ := fixed_evidence H1 hi.1.2
    obtain ⟨u,hget'',hu⟩ := fixed_evidence H2 hi.2
    rw [hget] at hget' hget''
    have heq := Option.some.inj hget'
    have heq' := Option.some.inj hget''
    subst c
    subst u
    refine ⟨a,hget,fun g hg => ?_⟩
    have he : g = 0 ∨ g = 1 ∨ g = 2 := by
      have had : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 := by omega
      exact had.imp (fun he => Fin.ext he) (fun h => h.imp (fun he => Fin.ext he) (fun he => Fin.ext he))
    rcases he with rfl | rfl | rfl
    · simpa only [e0] using ha
    · simpa only [e1] using hc
    · simpa only [e2] using hu)
  have h32 : r3.code ≤ r2.code := by rw [e3,e2]; exact rows_sorted hn 2 3 (by decide)
  have hd3 : r3.code &&& (r0.code ||| r1.code ||| r2.code) = 0 := by
    rw [e3,e0,e1,e2,Nat.and_or_distrib_left,Nat.and_or_distrib_left,
      rows_separate l 3 0 (by decide),rows_separate l 3 1 (by decide),rows_separate l 3 2 (by decide)]; rfl
  have hu3 : r3.upper ≤ r0.code := by rw [e0]; exact cpass3.1
  have hb3 : r3.bad &&& (r0.fixed &&& r1.fixed &&& r2.fixed) = 0 := cpass3.2
  have hp : r0.points ||| r1.points ||| r2.points ||| r3.points = rowsPointUnion p l := by
    rw [p0,p1,p2,p3]
    simp only [rowsPointUnion,allPoints,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,
      List.foldr_nil,Nat.or_zero,Nat.or_assoc]
    rfl
  have cover : (d.triplePts ||| (r0.points ||| r1.points ||| r2.points)) ||| r3.points = 4064 := by
    rw [Nat.or_assoc, htp, hp, support_rows hv]
  have s1 := hs r0 h0
  simp only [step1, if_pos top] at s1
  have s2 := step1Loop_sound d (d.attNum == d.num) (if (d.attNum == d.num) then 0 else 2 ^ d.attNum - 1) r0 d.rs hsort s1 r1 h1 h10 hd1 hu1 hb1
  have s3 := step2Direct_sound d (d.attNum == d.num) (if (d.attNum == d.num) then 0 else 2 ^ d.attNum - 1) r0.code r1.code (r0.code ||| r1.code) (r0.fixed &&& r1.fixed) (r0.points ||| r1.points) (r0.m0 &&& r1.m1) d.rs hsort s2 r2 h2 h21 hd2 hu2 hb2
  have hex : ∃ i, (r0.m0 &&& r1.m1 &&& r2.m2 &&& r3.m3).testBit i = true ∧
      (i < d.attNum ∨ rowsPointUnion p l = 4064) := by
    by_cases hall : d.attNum = d.num
    · have hbeq : (d.attNum == d.num) = true := beq_iff_eq.mpr hall
      simp only [hbeq, ↓reduceIte] at s3
      have hnz := step3Direct_sound r0.code r2.code (r0.code ||| r1.code ||| r2.code) (r0.fixed &&& r1.fixed &&& r2.fixed) (d.triplePts ||| (r0.points ||| r1.points ||| r2.points)) (r0.m0 &&& r1.m1 &&& r2.m2) d.rs hsort s3 r3 h3 h32 hd3 hu3 hb3 cover
      obtain ⟨i, hi⟩ := find_bit hnz
      have hi0 : r0.m0.testBit i = true := by
        simp only [Nat.testBit_and, Bool.and_eq_true] at hi
        exact hi.1.1.1
      have hrv0 := hrow r0 h0
      simp only [rowValid, Bool.and_eq_true] at hrv0
      have hilt := (maskValid_sound hrv0.1.1.1 hi0).1
      exact ⟨i, hi, Or.inl (hall ▸ hilt)⟩
    · have hbeq : (d.attNum == d.num) = false := beq_false_of_ne hall
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at s3
      have hdisj := step3DirectFlex_sound (2 ^ d.attNum - 1) r0.code r2.code (r0.code ||| r1.code ||| r2.code) (r0.fixed &&& r1.fixed &&& r2.fixed) (r0.points ||| r1.points ||| r2.points) (d.triplePts ||| (r0.points ||| r1.points ||| r2.points)) (r0.m0 &&& r1.m1 &&& r2.m2) d.rs hsort s3 r3 h3 h32 hd3 hu3 hb3 cover
      rcases hdisj with hnz | ⟨hfull, hnz⟩
      · obtain ⟨i, hi⟩ := find_bit hnz
        rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
        exact ⟨i, hi.1, Or.inl hi.2⟩
      · obtain ⟨i, hi⟩ := find_bit hnz
        exact ⟨i, hi, Or.inr (hp ▸ hfull)⟩
  obtain ⟨i, hmask, hright_case⟩ := hex
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at hmask
  obtain ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩ := by simpa only [Bool.and_eq_true] using hmask
  have hrv0 := hrow r0 h0; simp only [rowValid, Bool.and_eq_true] at hrv0
  have hrv1 := hrow r1 h1; simp only [rowValid, Bool.and_eq_true] at hrv1
  have hrv2 := hrow r2 h2; simp only [rowValid, Bool.and_eq_true] at hrv2
  have hrv3 := hrow r3 h3; simp only [rowValid, Bool.and_eq_true] at hrv3
  have M0 := maskValid_sound hrv0.1.1.1 ha0
  have M1 := maskValid_sound hrv1.1.1.2 ha1
  have M2 := maskValid_sound hrv2.1.2 ha2
  have M3 := maskValid_sound hrv3.2 ha3
  obtain ⟨hc, hb, hatt⟩ := hseed i M0.1
  have hOK : rightOK (d.pcs.get i) (rowsPointUnion p l) = true := by
    rcases hright_case with hlt | hfull
    · exact attendAll_sound _ (hatt hlt) _
    · rw [hfull]; exact rightOK_full _
  apply template_sound p (d.pcs.get i) l hc _ hOK
  intro f
  have h : f.val = 0 ∨ f.val = 1 ∨ f.val = 2 ∨ f.val = 3 := by omega
  have h' : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 :=
    h.imp (fun h => Fin.ext h) (fun k => k.imp (fun h => Fin.ext h)
      (fun k => k.imp (fun h => Fin.ext h) (fun h => Fin.ext h)))
  rcases h' with rfl | rfl | rfl | rfl
  · apply fastSide_sound hc hb; simpa only [e0, p0] using M0.2
  · apply fastSide_sound hc hb; simpa only [e1, p1] using M1.2
  · apply fastSide_sound hc hb; simpa only [e2, p2] using M2.2
  · apply fastSide_sound hc hb; simpa only [e3, p3] using M3.2

private theorem profile_sound (p : Prof) (d : Data)
    (hshape : shapeOK p d = true) (hsort : isSorted d.rs = true)
    (hseed : ∀ i < d.num, coneOK p (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true ∧
      (i < d.attNum → attendAll (d.pcs.get i) = true))
    (hrow : ∀ r ∈ d.rs, rowValid d r = true)
    (hs : ∀ r ∈ d.rs, step1 d r = true)
    (label : Nat → Fin 5) (hv : Valid (innerLines (profile p) label)) :
    ∃ cs, checkColors (innerLines (profile p) label) cs = true := by
  let l : Labels p := fun j => label (bare p j)
  rw [← words_inner p label] at hv ⊢
  obtain ⟨k,⟨e,he,hm⟩,hn⟩ := max_relabel p l
  have hk := valid_masks (words_bound p k) (affected_valid he _ _ hm (space_of_valid (words_bound p l) hv))
  obtain ⟨cs,hcs⟩ := step_sound hk hn hshape hsort hseed hrow hs
  apply result_color _ (words_bound p l)
  apply pullback he
  change stateOf12 (words p k) = (stateOf12 (words p l)).image (map e.toEmbedding) at hm
  dsimp only
  rw [← hm]
  exact color_result _ _ (words_bound p k) hcs

private theorem seed_sound {p : Prof} {d : Data} (h : seedValid p d 0 d.num = true)
    (i : Nat) (hi : i < d.num) :
    coneOK p (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true ∧
      (i < d.attNum → attendAll (d.pcs.get i) = true) := by
  have hv := List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
  exact ⟨fastCone_sound hv.1.1, hv.1.2, fun hlt => hv.2.resolve_left (not_not.mpr hlt)⟩

private theorem seed_join {p : Prof} {d : Data} {s n m : Nat}
    (h : seedValid p d s n = true) (h' : seedValid p d (s+n) m = true) :
    seedValid p d s (n+m) = true := by
  have e : List.range' s (n+m) = List.range' s n ++ List.range' (s+n) m := by
    rw [List.range'_eq_append_iff]
    exact ⟨n, by omega, rfl, by simp⟩
  unfold seedValid at h h' ⊢
  rw [e, List.all_append, h, h']
  rfl

private def allRange (f : RowInfo → Bool) : List RowInfo → Nat → Nat → Bool
  | [], _, _ => true
  | _ :: rs, start + 1, len => allRange f rs start len
  | _, 0, 0 => true
  | r :: rs, 0, len + 1 => f r && allRange f rs 0 len

private theorem allRange_join (f : RowInfo → Bool) (rs : List RowInfo) (s n m : Nat)
    (h1 : allRange f rs s n = true) (h2 : allRange f rs (s + n) m = true) :
    allRange f rs s (n + m) = true := by
  induction rs generalizing s n with
  | nil => simp [allRange]
  | cons r rs ih =>
    cases s with
    | zero =>
      cases n with
      | zero => simpa using h2
      | succ n =>
        rw [Nat.zero_add] at h2
        rw [Nat.succ_add]
        simp only [allRange, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih 0 n h1.2 (by simpa [allRange] using h2)⟩
    | succ s =>
      rw [Nat.succ_add] at h2
      simpa only [allRange] using ih s n h1 h2

private theorem allRange_sound (f : RowInfo → Bool) (rs : List RowInfo) (n : Nat)
    (hn : rs.length ≤ n) (h : allRange f rs 0 n = true) :
    ∀ r ∈ rs, f r = true := by
  induction rs generalizing n with
  | nil => simp
  | cons a rs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [allRange, Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.1
      · exact ih n (by simpa using hn) h.2 r hr

private def pack0 : Packs :=
(.leaf [⟨0x741600000, 0x17c58b, 0x3ddee, 0xf1090503⟩, ⟨0x7e11b425, 0x15af8c, 0x17eeee361ab7, 0xb96b37c7⟩, ⟨0x70161c000, 0x1da32e, 0x51b537a, 0x73ad0503⟩])


private def data0 : Data :=
  { triplePts := 4064
    actions := [(0xab8976543210, 0x6234510), (0x98ba76543210, 0x1534260), (0x89ab76543210, 0x1243560), (0xab9867543210, 0x6325410), (0xba8967543210, 0x6452310), (0x89ba67543210, 0x1425360), (0x98ab67543210, 0x1352460), (0xba7698543210, 0x6453201), (0xab6798543210, 0x6235401), (0x76ba98543210, 0x435261), (0x67ab98543210, 0x253461), (0xab7689543210, 0x6324501), (0xba6789543210, 0x6542301), (0x67ba89543210, 0x524361), (0x76ab89543210, 0x342561), (0x9876ba543210, 0x1354206), (0x8967ba543210, 0x1245306), (0x7698ba543210, 0x345216), (0x6789ba543210, 0x254316), (0x8976ab543210, 0x1423506), (0x9867ab543210, 0x1532406), (0x6798ab543210, 0x523416), (0x7689ab543210, 0x432516), (0xb9a875643210, 0x5643120), (0xa8b975643210, 0x2634150), (0x9b8a75643210, 0x5134620), (0x8a9b75643210, 0x2143650), (0x9ba857643210, 0x5316420), (0x8ab957643210, 0x2416350), (0xb98a57643210, 0x5461320)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x3fffffff, 0x2, 0x2, 0x6, 0x7⟩,
  ⟨1, 224, 64, 0x7fff80, 0x3f80007f, 0x0, 0x0, 0x4, 0x1⟩,
  ⟨2, 800, 64, 0x3f806666, 0x660019, 0x0, 0x4, 0x1, 0x1⟩,
  ⟨4, 1344, 64, 0x3e7d7d7d, 0x28282, 0x0, 0x0, 0x0, 0x2⟩,
  ⟨8, 1664, 64, 0x1b07ab2b, 0x4a80484, 0x0, 0x0, 0x3, 0x1⟩,
  ⟨16, 2432, 64, 0x200484d0, 0x4835004, 0x0, 0x0, 0x1, 0x0⟩,
  ⟨32, 2624, 64, 0x1800000, 0x303002, 0x0, 0x3, 0x0, 0x0⟩,
  ⟨64, 3104, 64, 0x0, 0x1999, 0x7, 0x0, 0x0, 0x0⟩
]
    pcs := pack0
    num := 3
    attNum := 3 }

set_option maxHeartbeats 1000000 in
private theorem shape0 : shapeOK 0 data0 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered0 : isSorted data0.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_0 : seedValid 0 data0 0 3 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds0 : ∀ j < data0.num,
    coneOK 0 (data0.pcs.get j) = true ∧ checkedBans (data0.pcs.get j) = true ∧
      (j < data0.attNum → attendAll (data0.pcs.get j) = true) :=
  @seed_sound 0 data0 seed0_0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_0 : allRange (rowValid data0) data0.rs 0 8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_0 : allRange (step1 data0) data0.rs 0 8 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows0 : ∀ r ∈ data0.rs, rowValid data0 r = true :=
  allRange_sound (rowValid data0) data0.rs 8 (by decide) v0_0

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps0 : ∀ r ∈ data0.rs, step1 data0 r = true :=
  allRange_sound (step1 data0) data0.rs 8 (by decide) s0_0

private def pack1 : Packs :=
(.branch 4
(.leaf [⟨0x2b0010840, 0x7d6ceb1, 0x2ee8e, 0x110d0743⟩, ⟨0x4a7000084, 0x2dcebda, 0xfaba6b, 0x3b09250b⟩, ⟨0x721a00000, 0x2c67a72, 0x3dddd, 0xb9090503⟩, ⟨0x550080402, 0x43eb5ce, 0x1a8fad, 0x11492523⟩])
(.leaf [⟨0x494c70082, 0x7751977, 0x1bd2b238a, 0x574f0707⟩, ⟨0xe63a0000, 0x2bb386f, 0x615f37a, 0x9bad0503⟩, ⟨0xb1cc7808, 0x6f5f54e, 0x6159457b1f, 0x1f8f3d83⟩, ⟨0x662000401, 0x23b474f, 0x178d75, 0x31094523⟩, ⟨0x13c532354, 0x6f59d7a, 0x35e5a329f13, 0x9b1fa71f⟩]))


private def data1 : Data :=
  { triplePts := 4064
    actions := [(0x89ab76543210, 0x867123450), (0xba7698543210, 0x786534201), (0x67ab98543210, 0x768024351), (0x8976ab543210, 0x687132405), (0x6798ab543210, 0x678042315), (0xb9a875643210, 0x867453120), (0x8a9b75643210, 0x876213540), (0xb975a8643210, 0x687435102), (0x579ba8643210, 0x678015342), (0x8a759b643210, 0x786231504), (0x57a89b643210, 0x768051324), (0xb7a695843210, 0x768354021), (0x6a7b95843210, 0x786204531), (0xb795a6843210, 0x678345012), (0x597ba6843210, 0x687105432), (0x6a957b843210, 0x876240513), (0x59a67b843210, 0x867150423), (0x8796a5b43210, 0x678312045), (0x6978a5b43210, 0x687402135), (0x87a596b43210, 0x768321054), (0x5a7896b43210, 0x786501234), (0x69a578b43210, 0x867420153), (0x5a9678b43210, 0x876510243)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7fffff, 0x100, 0x140, 0x170, 0x176⟩,
  ⟨1, 224, 32, 0x7fff9e, 0x61, 0x0, 0x10, 0x16, 0x8f⟩,
  ⟨2, 800, 32, 0x7f5d65, 0xa010, 0x0, 0x0, 0x5, 0xad⟩,
  ⟨4, 1344, 32, 0x1d75d, 0x500002, 0x0, 0x20, 0x6, 0xf⟩,
  ⟨8, 2432, 32, 0x7986, 0x61, 0x0, 0x10, 0x7, 0x9⟩,
  ⟨16, 2624, 32, 0x10c20, 0xa010, 0x0, 0x25, 0x87, 0xa⟩,
  ⟨32, 3104, 32, 0x0, 0x500002, 0x65, 0x127, 0xf, 0x28⟩,
  ⟨64, 640, 256, 0x2f6dbd, 0x509242, 0x0, 0x0, 0x38, 0x0⟩,
  ⟨68, 1984, 264, 0x2ffffd, 0x500002, 0x0, 0x0, 0xa0, 0x0⟩,
  ⟨96, 3744, 264, 0x2f6dbd, 0x500002, 0x0, 0x0, 0xe, 0x0⟩,
  ⟨128, 1152, 256, 0x14528a, 0x42a150, 0x0, 0x9b, 0x0, 0x0⟩,
  ⟨130, 1952, 264, 0x5653ca, 0xa010, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨144, 3776, 264, 0x14528a, 0xa010, 0x0, 0xac, 0x0, 0x0⟩,
  ⟨256, 1536, 256, 0x0, 0x618061, 0x15b, 0x0, 0x0, 0x0⟩,
  ⟨257, 1760, 264, 0x618000, 0x61, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨264, 3968, 264, 0x0, 0x61, 0xfe, 0x0, 0x0, 0x0⟩
]
    pcs := pack1
    num := 9
    attNum := 9 }

set_option maxHeartbeats 1000000 in
private theorem shape1 : shapeOK 1 data1 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered1 : isSorted data1.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_1 : seedValid 1 data1 0 9 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds1 : ∀ j < data1.num,
    coneOK 1 (data1.pcs.get j) = true ∧ checkedBans (data1.pcs.get j) = true ∧
      (j < data1.attNum → attendAll (data1.pcs.get j) = true) :=
  @seed_sound 1 data1 seed0_1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_1 : allRange (rowValid data1) data1.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_1 : allRange (step1 data1) data1.rs 0 16 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows1 : ∀ r ∈ data1.rs, rowValid data1 r = true :=
  allRange_sound (rowValid data1) data1.rs 16 (by decide) v0_1

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps1 : ∀ r ∈ data1.rs, step1 data1 r = true :=
  allRange_sound (step1 data1) data1.rs 16 (by decide) s0_1

private def pack2 : Packs :=
(.branch 23
(.branch 11
(.branch 5
(.leaf [⟨0x232b28002, 0x1fcd4b377, 0x6ad1aa2, 0x1f3d0507⟩, ⟨0x318a00108, 0x16a3bf395, 0x1f667b, 0x5b09850b⟩, ⟨0x5c0080101, 0x123a891de, 0x1bd18d, 0x11490723⟩, ⟨0x190901002, 0x1b337df1e, 0x2f45d, 0x150b0d23⟩, ⟨0x7e0e0081, 0x1b3eade8e, 0x2f2e99da, 0x3b9b0d07⟩])
(.leaf [⟨0x161682000, 0xcd8565eb, 0xfae3ef, 0xd3298503⟩, ⟨0x4d0080110, 0x193bf4bca, 0x1a8e72, 0x110b4507⟩, ⟨0x612c20000, 0x15cdea3f3, 0x147469, 0x370b0503⟩, ⟨0x388c00080, 0x1beac9ad7, 0x3d6b5, 0x5d092503⟩, ⟨0x78c69908, 0x1fca71caf, 0xbaa68cccb, 0x3d1f4f0b⟩, ⟨0x2ca400001, 0xb177df0e, 0x1a85af, 0x75090583⟩]))
(.branch 6
(.leaf [⟨0x450408828, 0x9af89bbb, 0xd42e6c, 0x15890733⟩, ⟨0x13c800808, 0xef871cbd, 0xbf3aa4, 0x3d091513⟩, ⟨0xe0101801, 0x1b53df2ae, 0x1c551a, 0x110d1d07⟩, ⟨0x520005404, 0x16c5f63d5, 0x1c6ecb, 0x11890f0b⟩, ⟨0x350108400, 0xd42aebcb, 0x37bf6, 0x11c94503⟩, ⟨0x5a0080084, 0x119f56f4b, 0x17707e, 0x110b8543⟩])
(.leaf [⟨0x6c2008001, 0x1e7372d44, 0x17707d, 0x13890523⟩, ⟨0x4a6800001, 0x1b4abface, 0x2f5cd, 0x97090523⟩, ⟨0x650020802, 0xfcddac65, 0x178d6f, 0x11292583⟩, ⟨0x165221040, 0x18f2ed4fe, 0x51d62bb, 0x570d850b⟩, ⟨0x4b2880000, 0x1aca714e7, 0x1bd157, 0x35890503⟩, ⟨0x29a551000, 0x1d7af1cea, 0x370cda8c, 0x3b2f1503⟩])))
(.branch 11
(.branch 5
(.leaf [⟨0x19464e600, 0x15e3ef58c, 0xdeafa5563, 0xd53d3d03⟩, ⟨0xfc000800, 0x196f49f63, 0x1c6ad1, 0x1d090703⟩, ⟨0x16530c200, 0xf7c69b3a, 0x30f4e5ab, 0x736d0d03⟩, ⟨0x630820800, 0x1614ebe56, 0x185ff6, 0x91494503⟩, ⟨0x651400800, 0x114eb1d7b, 0x1f0a79, 0x93090703⟩])
(.leaf [⟨0x78021800, 0x114d7fd4b, 0x3d30f, 0x13198703⟩, ⟨0x740000188, 0xe7ab1dec, 0x177172, 0x11096507⟩, ⟨0x6a0844000, 0x1de37a374, 0x170e95, 0x152d0503⟩, ⟨0x660020880, 0x13cf8b3aa, 0x1a8eb9, 0x110d8703⟩, ⟨0x660004808, 0x1bd3f32ac, 0x1a8f9b, 0x11490d0b⟩, ⟨0x49a880002, 0x1395f654b, 0xa3bd4e, 0x790b0543⟩]))
(.branch 6
(.leaf [⟨0x1a8a09000, 0xb7b91afc, 0x17237e, 0x37894503⟩, ⟨0x1aa805000, 0x1e197d656, 0x1ae2be, 0x57894503⟩, ⟨0x514c00400, 0x1345a8acf, 0x1c5a77, 0x73098503⟩, ⟨0x23a804008, 0xbe94d2f7, 0xd42ecd, 0x9d0b0523⟩, ⟨0x77002000, 0x193f7437a, 0x3529d, 0x1f092503⟩, ⟨0x358400008, 0x13d3f641c, 0x1f0a6a, 0x33090507⟩])
(.leaf [⟨0xb4d44000, 0x11fcc95f5, 0x5dea3aa, 0x376d0503⟩, ⟨0x161ca68a3, 0x96eedf8a, 0x185e5998d6e7, 0x9b5b2f9b⟩, ⟨0x340300402, 0x16b9f629d, 0x1f0f3e, 0x91198543⟩, ⟨0x470041400, 0x111575ccf, 0x1c5df5, 0x11896503⟩, ⟨0x700e00008, 0x16b3baf8d, 0x1b8472, 0x57090507⟩, ⟨0x682a2c000, 0x16addbdcd, 0x7191e8e, 0x974f0503⟩]))))


private def data2 : Data :=
  { triplePts := 4064
    actions := [(0xab8976543210, 0x9a785642310), (0x98ba76543210, 0x9a658713240), (0x89ab76543210, 0xa9567812340), (0xb9a875643210, 0xa9867534120), (0xa8b975643210, 0x9a758624130), (0x9b8a75643210, 0x9a685731420), (0x8a9b75643210, 0xa9576821430)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7f, 0x20000000000, 0x20000800200, 0x230002c00211, 0x337e02d417b3⟩,
  ⟨1, 224, 1, 0x0, 0x7f, 0x200, 0x10000000001, 0x40313, 0x5ebef⟩,
  ⟨2, 800, 16, 0x7e, 0x1, 0x0, 0x1, 0x2800183, 0x6c691fcef⟩,
  ⟨4, 1344, 16, 0x65, 0x2, 0x0, 0x1, 0x8114be, 0x42d3fe8d5⟩,
  ⟨8, 2624, 16, 0x18, 0x2, 0x0, 0x3, 0x4244210d6b, 0x590fdf38⟩,
  ⟨16, 3104, 16, 0x0, 0x1, 0x800003, 0x204e10519, 0x3811dbe, 0x808153adb0e⟩,
  ⟨32, 384, 256, 0x77, 0x8, 0x0, 0x400118, 0x8064061ca3d, 0x46019b21f22⟩,
  ⟨40, 3008, 260, 0x7f, 0x0, 0x0, 0x200000040080, 0x240254142, 0x51096940⟩,
  ⟨48, 3488, 260, 0x77, 0x0, 0x0, 0x1009, 0x4282314e8, 0x9842bb208⟩,
  ⟨64, 640, 256, 0x1e, 0x40, 0x0, 0x40002a, 0x2212a3a8fc, 0xa819101a81⟩,
  ⟨68, 1984, 260, 0x5e, 0x0, 0x0, 0x0, 0x4080208042c, 0x12428a000⟩,
  ⟨80, 3744, 260, 0x1e, 0x0, 0x0, 0x161, 0x1042010f08f6, 0x80b11ac800⟩,
  ⟨128, 1152, 256, 0x21, 0x40, 0x0, 0x400088aa76, 0xdd49ae281, 0x800⟩,
  ⟨130, 1952, 260, 0x61, 0x0, 0x0, 0x22c2074, 0x39c13c3102, 0x100000000⟩,
  ⟨136, 3776, 260, 0x21, 0x0, 0x0, 0x146802420c89, 0x90ac22d221, 0x800⟩,
  ⟨256, 2176, 256, 0x0, 0x8, 0xa5f, 0x81dbdc9f304, 0x102180800, 0x0⟩,
  ⟨258, 2976, 260, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨260, 3520, 260, 0x0, 0x0, 0x200002648bef, 0x36db6fc585, 0x100001802, 0x0⟩,
  ⟨512, 2304, 1024, 0x33, 0x4c, 0x0, 0x926187b1e, 0x0, 0x0⟩,
  ⟨513, 2528, 1025, 0x33, 0x4c, 0x0, 0x18140300024, 0x0, 0x0⟩,
  ⟨576, 2944, 1280, 0x3f, 0x40, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨640, 3456, 1280, 0x33, 0x40, 0x0, 0xc20bf, 0x0, 0x0⟩,
  ⟨1024, 1536, 1024, 0x0, 0x4c, 0x1023201f7e1f, 0x0, 0x0, 0x0⟩,
  ⟨1025, 1760, 1025, 0x0, 0x4c, 0x59bfcb1d84, 0x0, 0x0, 0x0⟩,
  ⟨1056, 1920, 1280, 0x44, 0x8, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨1280, 3712, 1280, 0x0, 0x8, 0x5e1623c72ff, 0x0, 0x0, 0x0⟩,
  ⟨1536, 3840, 1536, 0x0, 0x7f, 0x11119e39580, 0x0, 0x0, 0x0⟩,
  ⟨1537, 4064, 1537, 0x0, 0x7f, 0x81fdfa00000, 0x0, 0x0, 0x0⟩
]
    pcs := pack2
    num := 46
    attNum := 46 }

set_option maxHeartbeats 1000000 in
private theorem shape2 : shapeOK 2 data2 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered2 : isSorted data2.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_2 : seedValid 2 data2 0 46 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds2 : ∀ j < data2.num,
    coneOK 2 (data2.pcs.get j) = true ∧ checkedBans (data2.pcs.get j) = true ∧
      (j < data2.attNum → attendAll (data2.pcs.get j) = true) :=
  @seed_sound 2 data2 seed0_2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_2 : allRange (rowValid data2) data2.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_2 : allRange (rowValid data2) data2.rs 16 12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_2 : allRange (step1 data2) data2.rs 0 28 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows2 : ∀ r ∈ data2.rs, rowValid data2 r = true :=
  allRange_sound (rowValid data2) data2.rs 28 (by decide) (allRange_join (rowValid data2) data2.rs 0 16 12 v0_2 v16_2)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps2 : ∀ r ∈ data2.rs, step1 data2 r = true :=
  allRange_sound (step1 data2) data2.rs 28 (by decide) s0_2

private def pack3 : Packs :=
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x4a33c0b00, 0x1e41e629d, 0xb82bd5d71, 0xb56d6703⟩, ⟨0x543494002, 0xa9e7f98d, 0x5d9aab3, 0x5d6d050b⟩, ⟨0x640000492, 0x1f9454b8f, 0x2e7b5, 0x11094d63⟩, ⟨0x165802001, 0xfd9495af, 0xf872f6, 0x9b094543⟩, ⟨0x432021004, 0x12d86bd8f, 0x1c5ffa, 0x91898507⟩, ⟨0x3600200c0, 0x1f3b5225e, 0x170ffb, 0x1189850b⟩])
(.leaf [⟨0x664020801, 0x14ef4f4b3, 0xc2f71a, 0x19190d07⟩, ⟨0x2964100c0, 0x1365f2b79, 0x71595db, 0x1f890d0b⟩, ⟨0x640020901, 0xcd9665e9, 0x1c6df7, 0x1149c583⟩, ⟨0x29b098804, 0x1a55523c3, 0x35d4cc7f, 0x735b8583⟩, ⟨0x160082401, 0xe4dc9a83, 0x1bdbad, 0x11296523⟩, ⟨0xda501004, 0x129fce49d, 0xdcdd2b, 0x7319250b⟩]))
(.branch 6
(.leaf [⟨0x2e10400c0, 0x1dbea4270, 0xa37b6d, 0x31292523⟩, ⟨0xbc880800, 0x11537fdab, 0xe333d3, 0x9b0d0d03⟩, ⟨0x170023000, 0xff6be354, 0x170e69, 0x110b2703⟩, ⟨0x3c00080c0, 0xb42756e7, 0x1bd174, 0x11294513⟩, ⟨0x1d0080140, 0x1d9fd2d4b, 0x170fb5, 0x11494523⟩, ⟨0x390010140, 0xff67cd4a, 0x2ef75, 0x11294523⟩])
(.leaf [⟨0x467200000, 0x1f6f7446b, 0x1e8a56, 0x77090503⟩, ⟨0x360200048, 0xbf46dccc, 0x3dddd, 0x9109052b⟩, ⟨0x292c02000, 0x1edc6e6d4, 0x3d3f7, 0xd3098503⟩, ⟨0x19c800100, 0xffc7654c, 0x1c5a8b, 0x37090d03⟩, ⟨0x390100300, 0x149f4a6e6, 0x1bd1af, 0x1149a503⟩, ⟨0x238840400, 0x1f3ff2b4c, 0x1852a4, 0x17191503⟩, ⟨0x29a400104, 0x1bfdb989d, 0x172a5a, 0x37090d07⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x740200108, 0xf4b495e6, 0x1f515a, 0x31090d07⟩, ⟨0x15008a008, 0x176b72667, 0x1c5eba, 0x118d8507⟩, ⟨0x51588c000, 0x1f57494a6, 0x7d5dfba, 0xb9cd0503⟩, ⟨0x4d0080802, 0x1f6532acf, 0x1e8d5d, 0x11290d23⟩, ⟨0xf2101000, 0x19c47f02e, 0x1bd0b5, 0x15492503⟩, ⟨0x2aa800080, 0xf4eb700d, 0x1afbf3, 0xf1090d03⟩])
(.leaf [⟨0x642b2ac04, 0x1c5fdb58c, 0x51b1b9535b, 0x736d2f0b⟩, ⟨0x319c00080, 0xa679bf71, 0xf4157d, 0xb7092503⟩, ⟨0x621804800, 0x10df4f4ae, 0x187ccf, 0x590b8503⟩, ⟨0x235944000, 0x13fc76b4b, 0xf5a2bc, 0x1f9d0503⟩, ⟨0x650000d00, 0x1f1ff468d, 0x146f2b, 0x11093d03⟩, ⟨0x2c2d24000, 0x199d9cf4a, 0x716be7d, 0xb9ab0503⟩, ⟨0x6c0000901, 0x12168ebd4, 0x1c5dad, 0x11096523⟩]))
(.branch 6
(.leaf [⟨0x398c00000, 0x1943a702b, 0x17e177, 0xf1090503⟩, ⟨0x4c0249000, 0x14cd367d5, 0x2f3cb, 0x138b0d03⟩, ⟨0x6c0248000, 0x11b92de72, 0x3dcce, 0x194b0503⟩, ⟨0x640e54680, 0x969a3075, 0xa3ae6955f, 0x972fad03⟩, ⟨0x350002500, 0xacf2fc63, 0x178c5e, 0x11094f03⟩, ⟨0x3487192b8, 0x75f746a9, 0x3eed15fcd93, 0x9d8fd54f⟩])
(.leaf [⟨0x1600a6000, 0x1f6bed88b, 0x3e3f3, 0x11cb0d03⟩, ⟨0x4a6a00000, 0xff4fa875, 0x2ed4f, 0xf3090503⟩, ⟨0x13e034000, 0x1fa689d57, 0xd6e7ac, 0x79790503⟩, ⟨0x3c0202100, 0xa4465dcb, 0x1a8ebd, 0x1509a503⟩, ⟨0x467004000, 0x15954ada7, 0x1e87ed, 0xb9290503⟩, ⟨0x321a00040, 0xbd349cef, 0x1b8c9b, 0x5d09050b⟩, ⟨0x230000000, 0x1bfdba2ec, 0x146, 0x11090503⟩]))))


private def data3 : Data :=
  { triplePts := 4064
    actions := [(0x98ba76543210, 0x9a785613240), (0xab8967543210, 0x9a658742310), (0x89ab67543210, 0xa9567812340), (0xba7698543210, 0x86a59743201), (0x76ba98543210, 0x685a7903241), (0xab6789543210, 0x6897a542301), (0x67ab89543210, 0x86795a02341), (0x9876ba543210, 0x7596a813204), (0x7698ba543210, 0x57698a03214), (0x8967ab543210, 0x57a89612304), (0x6789ab543210, 0x758a6902314)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7ff, 0x80000000000, 0xa0080000001, 0x4a1488000203, 0x36a55c9342a8b⟩,
  ⟨1, 224, 16, 0x7f8, 0x7, 0x0, 0x2, 0x2001000000088, 0x14001e468726⟩,
  ⟨2, 800, 16, 0x55, 0x502, 0x0, 0x83, 0x10834a10e, 0x13710b79ff⟩,
  ⟨4, 1344, 8, 0x666, 0x199, 0x0, 0x2, 0x42abc, 0x10dafffc⟩,
  ⟨8, 2688, 8, 0x0, 0x199, 0x80000002, 0x2b6, 0x1400008229bf, 0x221adbfdfd⟩,
  ⟨12, 4032, 12, 0x0, 0x7ff, 0x80000000, 0x2401000000002, 0x20010324010c, 0x485a8160b450c⟩,
  ⟨16, 3104, 16, 0x0, 0x2a, 0x87, 0x4040904201e, 0x14012ce6eae, 0x41e688773⟩,
  ⟨32, 576, 1024, 0x7df, 0x20, 0x0, 0x0, 0x24fb3, 0x800bb80242⟩,
  ⟨48, 3680, 1025, 0x7df, 0x20, 0x0, 0x0, 0x20501648c4, 0x4021440c050⟩,
  ⟨64, 2112, 1024, 0x3be, 0x400, 0x0, 0x100000284, 0x98826773, 0x22188385a⟩,
  ⟨66, 2912, 1025, 0x3be, 0x400, 0x0, 0x20000a000820, 0x5e519040, 0x101821011060⟩,
  ⟨128, 384, 1024, 0x751, 0x20, 0x0, 0x80116978, 0x1111604c1be02, 0x200040⟩,
  ⟨144, 3488, 1025, 0x751, 0x20, 0x0, 0xa00e818, 0x148018d3c28, 0x4000⟩,
  ⟨160, 960, 1536, 0x7d5, 0x2a, 0x0, 0x0, 0x40058ca4b8, 0x0⟩,
  ⟨176, 4064, 1537, 0x7d5, 0x2a, 0x0, 0x0, 0x4804801840000, 0x0⟩,
  ⟨192, 2496, 1152, 0x7fb, 0x4, 0x0, 0x0, 0x400100c221a, 0x0⟩,
  ⟨256, 1152, 1024, 0x2a8, 0x400, 0x0, 0x140817b3f7ed, 0x8220404353, 0x0⟩,
  ⟨258, 1952, 1025, 0x2a8, 0x400, 0x0, 0x90041cee0891, 0xa078704010, 0x0⟩,
  ⟨288, 1728, 1152, 0x7f8, 0x4, 0x0, 0x11c0228340a, 0x20000744, 0x0⟩,
  ⟨320, 3264, 1536, 0x2a8, 0x502, 0x0, 0x1c058e8cb1, 0x0, 0x0⟩,
  ⟨322, 4064, 1537, 0x2a8, 0x502, 0x0, 0x5214004800001, 0x0, 0x0⟩,
  ⟨512, 2304, 1024, 0x3, 0x4, 0x0, 0x83736153f5, 0x0, 0x0⟩,
  ⟨513, 2528, 1025, 0x3, 0x4, 0x0, 0x8370700680, 0x0, 0x0⟩,
  ⟨544, 2880, 1152, 0x157, 0x400, 0x0, 0x202a20010a, 0x0, 0x0⟩,
  ⟨768, 3456, 1152, 0x20b, 0x20, 0x0, 0x204a00036e, 0x0, 0x0⟩,
  ⟨800, 4032, 1216, 0x34b, 0x4b4, 0x0, 0x8000008, 0x0, 0x0⟩,
  ⟨1024, 1536, 1024, 0x0, 0x4, 0x2000081011ffe, 0x0, 0x0, 0x0⟩,
  ⟨1025, 1760, 1025, 0x0, 0x4, 0x28fffea7b, 0x0, 0x0, 0x0⟩,
  ⟨1088, 3648, 1152, 0x84, 0x20, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨1152, 1920, 1152, 0x0, 0x400, 0x32a17a700fee, 0x0, 0x0, 0x0⟩,
  ⟨1216, 4032, 1216, 0x0, 0x4b4, 0x46a358000788, 0x0, 0x0, 0x0⟩,
  ⟨1536, 3840, 1536, 0x0, 0x7, 0x10179fdebb, 0x0, 0x0, 0x0⟩,
  ⟨1537, 4064, 1537, 0x0, 0x7, 0x5b55c05bee211, 0x0, 0x0, 0x0⟩
]
    pcs := pack3
    num := 51
    attNum := 50 }

set_option maxHeartbeats 1000000 in
private theorem shape3 : shapeOK 3 data3 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered3 : isSorted data3.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_3 : seedValid 3 data3 0 51 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds3 : ∀ j < data3.num,
    coneOK 3 (data3.pcs.get j) = true ∧ checkedBans (data3.pcs.get j) = true ∧
      (j < data3.attNum → attendAll (data3.pcs.get j) = true) :=
  @seed_sound 3 data3 seed0_3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_3 : allRange (rowValid data3) data3.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_3 : allRange (rowValid data3) data3.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_3 : allRange (rowValid data3) data3.rs 32 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_3 : allRange (step1 data3) data3.rs 0 33 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows3 : ∀ r ∈ data3.rs, rowValid data3 r = true :=
  allRange_sound (rowValid data3) data3.rs 33 (by decide) (allRange_join (rowValid data3) data3.rs 0 16 17 v0_3 (allRange_join (rowValid data3) data3.rs 16 16 1 v16_3 v32_3))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps3 : ∀ r ∈ data3.rs, step1 data3 r = true :=
  allRange_sound (step1 data3) data3.rs 33 (by decide) s0_3

private def pack4 : Packs :=
(.branch 51
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x29390d008, 0x2d717cfe8d, 0x146b94c9b, 0x755d0d0b⟩, ⟨0x272100008, 0x7a9956ed0f, 0x1f0ace, 0x190b0543⟩, ⟨0xd5400840, 0x3aaee713f2, 0xa3a767, 0x3d091583⟩, ⟨0x494000806, 0x2c5dfa99ea, 0x1872e3, 0x13090d1b⟩, ⟨0x780008201, 0x593acd7655, 0x1b8b8e, 0x11490743⟩, ⟨0x464604808, 0x4ccbbf1b02, 0x7d7bdfd, 0xd9898523⟩])
(.leaf [⟨0x314d25602, 0x5ce1fb25cd, 0x519a3d495b, 0x1f9d3d0b⟩, ⟨0x130882008, 0x78755eb5a9, 0x1b865a, 0x190b0d07⟩, ⟨0x25010080a, 0x2d4d9f5e8b, 0x359df, 0x1119858b⟩, ⟨0x514670000, 0x2fae7fe74c, 0xb91b11, 0x371f0503⟩, ⟨0x270062000, 0x3bf734f4f4, 0x185f14, 0x111d1503⟩, ⟨0x169201000, 0x266e3dff74, 0x146ca9, 0x75090703⟩]))
(.branch 6
(.leaf [⟨0x682c00080, 0x4fdaa4ad5c, 0x1463f5, 0xd3092503⟩, ⟨0x465200800, 0x5dd957151f, 0x35ab7, 0x75098503⟩, ⟨0x520880088, 0x29cfbb7a5a, 0x356b5, 0x190d4523⟩, ⟨0x520a80400, 0x47ae3cff54, 0x2e561, 0x35190703⟩, ⟨0x250008848, 0x673d8693d6, 0x185555, 0x110d2527⟩, ⟨0x3600000c8, 0x69e54595af, 0x3ebaa, 0x11094527⟩])
(.leaf [⟨0x780008280, 0x772accad4f, 0x3dd8d, 0x11492703⟩, ⟨0x2620000c8, 0x67cf555a66, 0x187e62, 0x91090717⟩, ⟨0x661200800, 0x2ff4a61ab3, 0x37b7b, 0xb1090d03⟩, ⟨0x194718000, 0x38b1bcfb8a, 0x6bfbde5, 0xd9b90503⟩, ⟨0x380004242, 0x2b79ca1cfd, 0x1c64de, 0x110d0d4b⟩, ⟨0xb2b84800, 0x6efd32a46e, 0x370d13bc, 0x1fcb1503⟩, ⟨0x433880000, 0x4f91b0ea9f, 0x1ee374, 0x73190503⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x643400080, 0x3b7730f4f5, 0x1f05f1, 0xd5090703⟩, ⟨0x690800802, 0x3befc8f5a3, 0x185e4c, 0x13090713⟩, ⟨0x23b000200, 0x5f0c7fa54e, 0x185795, 0x5d092503⟩, ⟨0x38a800082, 0x47a95cff4e, 0xd42cea, 0x5d092507⟩, ⟨0x61a4b0000, 0x692a3d72ee, 0x7a1abf4, 0x3dd90503⟩, ⟨0x150080148, 0x7641526a83, 0x177f75, 0x11892563⟩])
(.leaf [⟨0x690840100, 0x2905cb93ab, 0x178c7d, 0x13892503⟩, ⟨0x560084008, 0x4bce553677, 0x178dea, 0x11a90507⟩, ⟨0x368020080, 0x46aee79374, 0x1e8dbd, 0x51892503⟩, ⟨0x525800001, 0x278fd65a7a, 0x1c6c9e, 0x5d090543⟩, ⟨0x1c4100101, 0x3bf75112f5, 0x1e8d77, 0x51294583⟩, ⟨0x1b8011000, 0x674dee5e8e, 0x37a96, 0x150d4503⟩, ⟨0x450e71880, 0x3b91dcfe8d, 0xa33c959a3, 0x5d3d5d03⟩]))
(.branch 6
(.leaf [⟨0x61d119a00, 0x390dcf01ca, 0xbba37caef, 0x37b9ad03⟩, ⟨0x2d0140100, 0x57178772b5, 0x2efc9, 0x118b0703⟩, ⟨0x388c00001, 0x5ec4374477, 0x147fab, 0xf109050b⟩, ⟨0x25a400400, 0x6f4e7fa4cd, 0x146774, 0x79091503⟩, ⟨0x178021000, 0x758ea9ebcc, 0x3dca4, 0x15191503⟩, ⟨0x3a8a00000, 0x7d153ac29f, 0x2fd9d, 0x79090503⟩])
(.leaf [⟨0x135212000, 0x2aeb38ed3a, 0x1efa67, 0xb3198503⟩, ⟨0xfc000800, 0x6b0bf6ce56, 0x187af1, 0x59090703⟩, ⟨0x29a400200, 0x57ce977872, 0x1c546b, 0x37090d03⟩, ⟨0x13c800108, 0x5273f5a9f1, 0x1afaaa, 0xb5092507⟩, ⟨0x2a2a02000, 0x6eeb5fd50e, 0x170669, 0x3b090703⟩, ⟨0x1cc804002, 0x334d5250fe, 0xc3fcef, 0xd9290583⟩, ⟨0x1a0300024, 0x7b7445139d, 0x187d13, 0x5119050f⟩]))))
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x7b004020, 0x769cc6a3af, 0xa363e5, 0xd3190523⟩, ⟨0x272100008, 0x7755c4dca7, 0x1c6a66, 0x13190543⟩, ⟨0x780800082, 0x3d4d5fc4ce, 0x3dcdd, 0x19090d23⟩, ⟨0x682c80001, 0x66695dfeae, 0x171772, 0x3b490507⟩, ⟨0x15d000002, 0x567d5a1cbb, 0x1855ee, 0xb5090543⟩, ⟨0x4c0080882, 0x52a3f8eddd, 0x1e8b3a, 0x11299507⟩])
(.leaf [⟨0x25350c020, 0x77ae2e62af, 0x28cb9564, 0x973d0513⟩, ⟨0x612008404, 0x5de5e9a066, 0x1bd36b, 0x1329250b⟩, ⟨0x232100404, 0x7b5f8b12f5, 0x1b86be, 0x190d8543⟩, ⟨0x1b0101004, 0x3aa2d6adcb, 0x1f0bcf, 0x11890783⟩, ⟨0x178000420, 0x42bcc6bdea, 0x2ee75, 0x13094523⟩, ⟨0x258000908, 0x3c695b157b, 0x1c5f3a, 0x91099507⟩]))
(.branch 6
(.leaf [⟨0x233882004, 0x4f7b415131, 0x5dcfbb6, 0xb3494543⟩, ⟨0x7b000020, 0x5fa62be363, 0x1466ba, 0x9d090507⟩, ⟨0x2d0042002, 0x438ebfea9c, 0x1e8ddd, 0x11890d23⟩, ⟨0x2a2724680, 0x2bafc792bb, 0xc2bca5ce5, 0x5d793d03⟩, ⟨0x13c234000, 0x3d8f561abe, 0x5e39662, 0x9b1f0503⟩, ⟨0x1c0602020, 0x4b8a7d7e55, 0x1a8c5e, 0x53090d43⟩])
(.leaf [⟨0x4c7000101, 0x735ac4ade5, 0x1bbab2, 0x3d094507⟩, ⟨0x70140028, 0x4b727def0d, 0x3e3de, 0x118b054b⟩, ⟨0x780c0008, 0x46b206ffab, 0x14634f, 0x132b0583⟩, ⟨0x580204124, 0x670fab957e, 0xa33b23, 0x1929151b⟩, ⟨0x2c8040003, 0x6f0abfba56, 0x1a846f, 0x150b05a3⟩, ⟨0x54400c400, 0x3b578772b5, 0x1c6c7b, 0x518b0d03⟩, ⟨0x4d0040022, 0x6861f5d5de, 0x170eaa, 0x110d0527⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x1c0108021, 0x4796a7eabb, 0x2f33e, 0x111b05c3⟩, ⟨0x5c0009080, 0x4cf1b17f4b, 0x146f9d, 0x11492d03⟩, ⟨0x160101088, 0x3da1af9abe, 0x3d5cd, 0x110d8723⟩, ⟨0x5c00001a0, 0x65cfa93b8c, 0x3dd73, 0x1109650b⟩, ⟨0x310908008, 0x3e7d4e95ac, 0x37dbf, 0x51c90583⟩, ⟨0x350022100, 0x3ff3a4a574, 0x187b2e, 0x11196503⟩])
(.leaf [⟨0x550080108, 0x274df9ddcc, 0x1f0a73, 0x110b450b⟩, ⟨0x311b00100, 0x33a6abeb39, 0xe35e8d, 0xb50b2503⟩, ⟨0x341108001, 0x4b794f17f5, 0x3e2a2, 0x131d0507⟩, ⟨0xda480000, 0x4bf765f395, 0x146b8a, 0x730d0503⟩, ⟨0x541401080, 0x3dbc28a5ee, 0x178769, 0x39092703⟩, ⟨0x4d0080900, 0x7b9996e4cf, 0x3eb9c, 0x11491d03⟩, ⟨0x534000404, 0x4d4bf31e9d, 0x2fd7e, 0x31098543⟩]))
(.branch 6
(.leaf [⟨0x434040208, 0x76562f29f5, 0x147b7a, 0x31298507⟩, ⟨0x19c400004, 0x6b0f56f68e, 0x35f8b, 0xd309050b⟩, ⟨0x740008009, 0x630c57b5b8, 0x178d55, 0x11290527⟩, ⟨0x710028004, 0x77759e558b, 0x3eaba, 0x118d0507⟩, ⟨0xbe000004, 0x5e53df9995, 0x146d5c, 0x79090513⟩, ⟨0x1e0082001, 0x685f36a41e, 0x170f7d, 0x11298523⟩])
(.leaf [⟨0x72100420, 0x64bbba3a7a, 0x2e26f, 0x130b2583⟩, ⟨0x2ca200100, 0x68e7b97a11, 0x1a8e75, 0xd3092503⟩, ⟨0x4700c0008, 0x3b963e6065, 0x147dd5, 0x118d0523⟩, ⟨0x329000084, 0x792e471377, 0x1e87eb, 0x9909250b⟩, ⟨0x29c440004, 0x72e8df5883, 0xbb9dd2, 0xd30d0507⟩, ⟨0x525924000, 0x68fd2aa47e, 0xbf5675, 0x796b0503⟩, ⟨0x75526295, 0x66eae513ee, 0x2fa9ccbc69c, 0x3d5d9d1f⟩])))))


private def data4 : Data :=
  { triplePts := 4064
    actions := [(0x98ba76543210, 0xcab7698451230), (0xba7698543210, 0x985cb74a63201), (0x76ba98543210, 0x95874cb6a0231), (0x9876ba543210, 0x764ca95b81203), (0x7698ba543210, 0x74695ca8b0213)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x1f, 0x20000000000000000000000000, 0x20000000040000006000000040, 0x300000000c0200006020a00241, 0x392428002d82cbdb643ba03a65⟩,
  ⟨1, 224, 8, 0x1e, 0x1, 0x0, 0x201, 0x2094403203865, 0x8004848941031e7ff61fa⟩,
  ⟨2, 800, 8, 0x5, 0x10, 0x0, 0x205, 0x50402eee09dd, 0x100060004902ce4b599f7359f⟩,
  ⟨4, 1344, 4, 0x0, 0x1f, 0x40, 0xa00aec, 0x40c18419267bbe, 0x8426a800102dcfcf5f55dc⟩,
  ⟨8, 3104, 8, 0x0, 0x2, 0x41, 0x100420040a3f, 0x8004019149bdb79af, 0x208009003bf746fcfb7⟩,
  ⟨16, 576, 2048, 0x1f, 0x0, 0x0, 0x40000001010004811, 0x800c0805c143a41c0c723, 0x1000591628e563e3410fa25⟩,
  ⟨24, 3680, 2049, 0x1f, 0x0, 0x0, 0x20200238, 0x1000000000288ed1047527128, 0x5df426090049064464730⟩,
  ⟨32, 2112, 2048, 0x1e, 0x0, 0x0, 0x43208c2396d, 0x800704800a10f161e0c6e1, 0x1010120882de2489aa8cacf⟩,
  ⟨34, 2912, 2049, 0x1e, 0x0, 0x0, 0x408c4409423f42, 0x40080204083325d2e588540, 0x10420429124a60188030502⟩,
  ⟨64, 384, 2048, 0x15, 0x0, 0x0, 0x400001010421814cd, 0x8c210c011e0028c081c7c3, 0x800004004ec5327238188a4f⟩,
  ⟨72, 3488, 2049, 0x15, 0x0, 0x0, 0x1000112030120a, 0x200800016010ef088a92708a, 0x540198025821221120464682⟩,
  ⟨80, 960, 3072, 0x1d, 0x2, 0x0, 0x102000608, 0x2000888300c680770a, 0x20604020a80029104444712⟩,
  ⟨88, 4064, 3073, 0x1d, 0x2, 0x0, 0x40002000000681000000208, 0x10800211031ed0042007008, 0x1881d2025000001000444600⟩,
  ⟨96, 2496, 2112, 0x1f, 0x0, 0x0, 0x20011100000040c, 0x200859041698a58d, 0x80400c1100f8d9d⟩,
  ⟨128, 640, 4096, 0x1d, 0x2, 0x0, 0x40000945080044400, 0x908154009f5e04e96141c4a2, 0x402100318e043215a02209a6d⟩,
  ⟨132, 1984, 4100, 0x1d, 0x2, 0x0, 0x540420004620, 0x40280152c850018c8a0, 0x800000000000002000c4490⟩,
  ⟨136, 3744, 4097, 0x1d, 0x2, 0x0, 0x404000890068000000c, 0x2206200008849024d609980e, 0x5029580000010b44088c17⟩,
  ⟨160, 2752, 4352, 0x1f, 0x0, 0x0, 0x1000090032c, 0x20010012880241050ac, 0x1000000044294⟩,
  ⟨256, 1152, 2048, 0xa, 0x0, 0x0, 0x808220000121b2a8569ae5ec, 0x94bca1a10042ba0e50751, 0x2000800402002410209207⟩,
  ⟨258, 1952, 2049, 0xa, 0x0, 0x0, 0x1000001000028e8f800f106700, 0x10450402078e007182e5c8500, 0x8c00020009000453400⟩,
  ⟨272, 1728, 2112, 0x1e, 0x0, 0x0, 0x208020040084582d513a882f, 0x80008400a0ad98b881d, 0x9c00400002550038015⟩,
  ⟨288, 3264, 3072, 0xa, 0x10, 0x0, 0x2140020ab051048422f62, 0x60217800021d4e4cf740, 0x42812000010006c602⟩,
  ⟨290, 4064, 3073, 0xa, 0x10, 0x0, 0x9004000102d2041008402700, 0x440802150a002180e488500, 0x400200428020000000000400⟩,
  ⟨512, 2176, 4096, 0xa, 0x10, 0x0, 0x4ce1207c2086500693f925, 0x8003004c2854204c32165c6b0, 0x5000008000419183008⟩,
  ⟨514, 2976, 4097, 0xa, 0x10, 0x0, 0x10900a8280e400104a24a87, 0x800541020037087142e8894, 0x20000020008208411050018⟩,
  ⟨516, 3520, 4100, 0xa, 0x10, 0x0, 0x100a840026800424, 0x1008042010100000c100134, 0x2080000000000000000101418⟩,
  ⟨528, 2752, 4352, 0x1e, 0x0, 0x0, 0x404012210cf04, 0x40002021ccf04, 0x8000200141400⟩,
  ⟨1024, 2304, 2048, 0x1, 0x0, 0x0, 0x100008000000064c88edf5139, 0xa0005ca850800b0c165c611, 0x0⟩,
  ⟨1025, 2528, 2049, 0x1, 0x0, 0x0, 0x10001020280012988ad8c9310, 0x60021091286300016090d1818, 0x0⟩,
  ⟨1040, 2880, 2112, 0x15, 0x0, 0x0, 0x4400010005a2588031, 0x440200c00824002eda5fb817, 0x0⟩,
  ⟨1152, 2944, 4352, 0x15, 0x0, 0x0, 0x2000035000c944738, 0x402101c20008418d40c, 0x0⟩,
  ⟨1280, 3456, 2112, 0x3, 0x0, 0x0, 0x10403c00081, 0x10210288000029377381d, 0x0⟩,
  ⟨1296, 4032, 2144, 0x13, 0xc, 0x0, 0x80000000400000000, 0x100800022290130815, 0x0⟩,
  ⟨2048, 1536, 2048, 0x0, 0x0, 0x500041ff, 0x30e4532ed2192eada4ed4d0, 0x0, 0x0⟩,
  ⟨2049, 1760, 2049, 0x0, 0x0, 0x1000032c3ffe7f, 0x41030323d15b2283bc8f9b93, 0x0, 0x0⟩,
  ⟨2080, 3648, 2112, 0x8, 0x0, 0x0, 0x4a1115822eba01f6d1f2148d, 0x0, 0x0⟩,
  ⟨2112, 1920, 2112, 0x0, 0x0, 0x100000000000000064a7e8e8b1, 0x2045201be110e733bb895, 0x0, 0x0⟩,
  ⟨2144, 4032, 2144, 0x0, 0xc, 0x1000000080000414ca0c00090, 0xe08311cc80088112611320085, 0x0, 0x0⟩,
  ⟨2560, 3712, 4352, 0xa, 0x0, 0x0, 0x4040000000080110a10dfb0, 0x0, 0x0⟩,
  ⟨3072, 3840, 3072, 0x0, 0x1, 0x200000001a20098ee727, 0x41802c0e3231d1d8fc7a9, 0x0, 0x0⟩,
  ⟨3073, 4064, 3073, 0x0, 0x1, 0x80000502017c920c88c622, 0x24050a03c24328800c8d8300, 0x0, 0x0⟩,
  ⟨4096, 2560, 4096, 0x0, 0x1, 0xce0111bf3fffe810d544b41fb, 0x0, 0x0, 0x0⟩,
  ⟨4097, 2784, 4097, 0x0, 0x1, 0x8247f4f82ca64769db722e25, 0x0, 0x0, 0x0⟩,
  ⟨4100, 3904, 4100, 0x0, 0x1, 0x15bb5d8a6b9d9af2f525baca, 0x0, 0x0, 0x0⟩,
  ⟨4160, 2944, 4352, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4352, 3712, 4352, 0x0, 0x0, 0x26f2d874f931ffdd7ae9cdfbc, 0x0, 0x0, 0x0⟩
]
    pcs := pack4
    num := 102
    attNum := 102 }

set_option maxHeartbeats 1000000 in
private theorem shape4 : shapeOK 4 data4 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered4 : isSorted data4.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_4 : seedValid 4 data4 0 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed64_4 : seedValid 4 data4 64 38 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds4 : ∀ j < data4.num,
    coneOK 4 (data4.pcs.get j) = true ∧ checkedBans (data4.pcs.get j) = true ∧
      (j < data4.attNum → attendAll (data4.pcs.get j) = true) :=
  @seed_sound 4 data4 (@seed_join 4 data4 0 64 38 seed0_4 seed64_4)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_4 : allRange (rowValid data4) data4.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_4 : allRange (rowValid data4) data4.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_4 : allRange (rowValid data4) data4.rs 32 14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_4 : allRange (step1 data4) data4.rs 0 45 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s45_4 : allRange (step1 data4) data4.rs 45 1 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows4 : ∀ r ∈ data4.rs, rowValid data4 r = true :=
  allRange_sound (rowValid data4) data4.rs 46 (by decide) (allRange_join (rowValid data4) data4.rs 0 16 30 v0_4 (allRange_join (rowValid data4) data4.rs 16 16 14 v16_4 v32_4))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps4 : ∀ r ∈ data4.rs, step1 data4 r = true :=
  allRange_sound (step1 data4) data4.rs 46 (by decide) (allRange_join (step1 data4) data4.rs 0 45 1 s0_4 s45_4)

private def pack5 : Packs :=
(.branch 26
(.branch 13
(.branch 6
(.leaf [⟨0x348a00108, 0x4cab2ba3ee, 0xa3b46e, 0x1f092543⟩, ⟨0x516400208, 0x23eb775f91, 0x1b97f5, 0x9b094523⟩, ⟨0x614c00808, 0x23bdb998fa, 0x1adddc, 0xf1090d13⟩, ⟨0x540025002, 0x53e3dd7475, 0x2ea72, 0x112b4507⟩, ⟨0x298c04010, 0x233bca9d7c, 0xf83bf5, 0xb9490523⟩, ⟨0x701010082, 0x539f53bc55, 0x3da76, 0x310b4543⟩])
(.leaf [⟨0x1a5924010, 0x53d4cdee55, 0x2ee9e97e, 0x5db90543⟩, ⟨0xb6900204, 0x2c7ea9eaf9, 0x5c39523, 0x9719150b⟩, ⟨0x348604108, 0x2a63f333bd, 0x519a28d, 0x1f0d0723⟩, ⟨0x78080410, 0x2e6ec853e3, 0x1ee72d, 0x19192523⟩, ⟨0x154100402, 0x59f12dcf95, 0x1464af, 0x150d2583⟩, ⟨0x4b0001014, 0x2f2fd5dcca, 0x2fc63, 0x1109071b⟩, ⟨0x2b8000210, 0x5c665fa729, 0x3dcea, 0x19092507⟩]))
(.branch 6
(.leaf [⟨0x686820101, 0x4eeac8a377, 0xdfdd0d, 0xf1190723⟩, ⟨0x594000104, 0x2f8d7a9717, 0x2fd6e, 0x31092543⟩, ⟨0x259240802, 0x786ccde357, 0xd563ea, 0x57892507⟩, ⟨0x388c34801, 0x766ed26357, 0x2f4cc57b, 0x1f3d850b⟩, ⟨0x4b0801010, 0x53d37f4ca9, 0x35ffa, 0x91098507⟩, ⟨0x1c4a0a000, 0x3c57eafba1, 0xf717a4, 0x5b191503⟩])
(.leaf [⟨0x4e0041001, 0x667c8aa37e, 0x35f7b, 0x1129850b⟩, ⟨0x4a0a80800, 0x267eab1afc, 0x2e374, 0x33491503⟩, ⟨0x388a08000, 0x2075f29f9a, 0x177671, 0x5b0b0503⟩, ⟨0x257042002, 0x5ece5b746b, 0x6a19f27, 0x9b191583⟩, ⟨0x4d0001802, 0x4a7ed1f350, 0x3dcf7, 0x11094d83⟩, ⟨0x560021080, 0x332a4f2d79, 0x2fc7b, 0x110b8d03⟩, ⟨0x542601008, 0x467cd6f4f1, 0x1e9ead, 0x97092523⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x4b0011800, 0x59bd68fc5c, 0x3ea5f, 0x110b8d03⟩, ⟨0x298c40000, 0x4a735bef51, 0x35779, 0xb90b0503⟩, ⟨0x2e8004800, 0x4e9fd6f072, 0x185e4c, 0x130b1503⟩, ⟨0x663000080, 0x6f5c58f45d, 0x2ee76, 0x53094503⟩, ⟨0x2b2100200, 0x5dde29731d, 0x1af167, 0x31198503⟩, ⟨0x4a68a4200, 0x4c7d6696be, 0x6ba9b14, 0x733d1503⟩])
(.leaf [⟨0x350520000, 0x43bbb99bd4, 0x1b8a55, 0x132d0503⟩, ⟨0x4d2080002, 0x3ba2f8ee65, 0x2ee6c, 0x13290513⟩, ⟨0x6c0404010, 0x2a737fb374, 0x37b8c, 0x510b0513⟩, ⟨0x1d8080002, 0x2b0ff31795, 0x1a8eeb, 0x1929050b⟩, ⟨0x541680001, 0x7ccdb1547e, 0x17ee73, 0xd349050b⟩, ⟨0x710010402, 0x4f9d56a3de, 0x2efcb, 0x1189070b⟩, ⟨0x741008001, 0x3362d55f31, 0x1f0a7f, 0x13890583⟩]))
(.branch 7
(.leaf [⟨0x4958a8980, 0x573bdcfc55, 0x173e5695c, 0x9b5d3d03⟩, ⟨0x298c41000, 0x4dde3e9ad0, 0xd7af67, 0xb5198503⟩, ⟨0x590809000, 0x6e6b55a3e6, 0x35fcd, 0x910b2503⟩, ⟨0x474040400, 0x4f4b775dd4, 0x2ee66, 0x13194503⟩, ⟨0x5c4404000, 0x7a5a0d3971, 0x187a7d, 0x93290503⟩, ⟨0x4b0080210, 0x531feb1ce8, 0x35feb, 0x1189250b⟩, ⟨0x466420001, 0x53dd4f7d11, 0x1e9b8b, 0x730b050b⟩])
(.leaf [⟨0x1dc400080, 0x79aa2d337e, 0xc3d7b9, 0xd9090703⟩, ⟨0x32d035002, 0x695a2ba3f5, 0x2e4ccc6b, 0x1f5b250b⟩, ⟨0x6a0044200, 0x5ccaed687d, 0x3dd67, 0x11398503⟩, ⟨0x388639000, 0x4a8deb5c7b, 0x38cf19eb, 0x5bb90d03⟩, ⟨0x2a0144004, 0x588ec5e53d, 0x2ff4b, 0x11ab050b⟩, ⟨0x647161184, 0x57d32b23af, 0xf5e53994e, 0x5d9b3743⟩, ⟨0x721000084, 0x29ee78e35f, 0x1bd06c, 0x13092513⟩]))))


private def data5 : Data :=
  { triplePts := 2016
    actions := [(0xba8967543210, 0xcab7698542310), (0xba7698543210, 0xc97b6a8543201), (0xba6789543210, 0xc79a8b6542301), (0xb9a875643210, 0xbca9854763120), (0xb98a57643210, 0xbac5498761320), (0xb975a8643210, 0xb95c4a8763102), (0xb9578a643210, 0xb59a8c4761302), (0xb8a965743210, 0xacb7654982130), (0xb89a56743210, 0xabc5476981230), (0xb865a9743210, 0xa75c4b6982103), (0xb8569a743210, 0xa57b6c4981203), (0xb7a695843210, 0x9c7b654a83021), (0xb795a6843210, 0x9b5c476a83012), (0xb76a59843210, 0x97c54b6a80321), (0xb7596a843210, 0x95b76c4a80312), (0xb6a785943210, 0x7c9a854b62031), (0xb685a7943210, 0x7a5c498b62013), (0xb67a58943210, 0x79c54a8b60231), (0xb6587a943210, 0x75a98c4b60213), (0xb59786a43210, 0x5b9a876c41032), (0xb58697a43210, 0x5a7b698c41023), (0xb57968a43210, 0x59b76a8c40132), (0xb56879a43210, 0x57a98b6c40123)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7fffff, 0x0, 0x8008000000000, 0xa808080010040, 0xae1908a65a1d7⟩,
  ⟨1, 224, 8, 0x7ffe66, 0x199, 0x0, 0x40, 0x117, 0x10002a392bdd4d⟩,
  ⟨2, 800, 8, 0x7aa998, 0x55001, 0x0, 0x2800080000004, 0x15f, 0x909da592b⟩,
  ⟨4, 1344, 8, 0x6055, 0x60502, 0x0, 0x0, 0x1153, 0x2801108eef⟩,
  ⟨8, 1664, 8, 0x0, 0x182a, 0x0, 0x41, 0x89af, 0x20284ae6ef8⟩,
  ⟨16, 1056, 256, 0x7fff8, 0x780007, 0x0, 0x10106, 0x1008949a4c8, 0x202680532b6⟩,
  ⟨32, 2080, 4096, 0x7ffff8, 0x7, 0x0, 0x98481, 0x213a09642028, 0x414256a5a7⟩,
  ⟨36, 3424, 4098, 0x7ffffd, 0x2, 0x0, 0x0, 0x10400001267000, 0x480103928428⟩,
  ⟨40, 3744, 4098, 0x7ffff8, 0x2, 0x0, 0x80041, 0x402062600123, 0x24544e80ca0⟩,
  ⟨64, 576, 256, 0x330033, 0x483304, 0x0, 0x208040002a, 0xb001023b8, 0x224001214f612⟩,
  ⟨80, 1632, 320, 0x337fb3, 0x4c804c, 0x0, 0x200164, 0x1136965294, 0x200015045210⟩,
  ⟨96, 2656, 4352, 0x7ffffb, 0x4, 0x0, 0x88000120, 0x80000401b, 0x10000001c280a⟩,
  ⟨128, 2112, 4096, 0x776677, 0x81100, 0x0, 0x0, 0x100001959a368, 0x2ea6745b0⟩,
  ⟨130, 2912, 4098, 0x7f6777, 0x1000, 0x0, 0x0, 0x4002019898c5, 0x429e1c05800⟩,
  ⟨136, 3776, 4098, 0x776677, 0x1000, 0x0, 0x0, 0x20000385a72c, 0x4125405860628⟩,
  ⟨144, 3168, 4352, 0x777ff7, 0x80000, 0x0, 0x0, 0x48d82a8d, 0x40218804ab8⟩,
  ⟨256, 384, 256, 0x0, 0x4c804c, 0x0, 0x1000001457812d, 0x4080010090680, 0x12680⟩,
  ⟨272, 1440, 320, 0x4ccc8, 0x483304, 0x0, 0x70047e, 0x10022880e04, 0x4044000228⟩,
  ⟨288, 2464, 4352, 0x7fffc8, 0x4, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨320, 960, 320, 0x0, 0x780007, 0x0, 0x100020016e, 0x140808a4, 0x5000608⟩,
  ⟨336, 2016, 336, 0x0, 0x7fffff, 0x0, 0x200000200064, 0x10066805204, 0x1000044000200⟩,
  ⟨352, 3040, 4416, 0x7ffff8, 0x7, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨384, 2496, 4352, 0x776677, 0x80000, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨400, 3552, 4416, 0x776677, 0x81100, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨512, 2176, 4096, 0x199e66, 0x440008, 0x0, 0x1391252c, 0x1065f897ca358, 0x1002005c023⟩,
  ⟨514, 2976, 4098, 0x599e6e, 0x40000, 0x0, 0x0, 0x25009c0d90a, 0x80110000822⟩,
  ⟨516, 3520, 4098, 0x199e66, 0x40000, 0x0, 0x420803a9001b8, 0x60c08844353, 0x82000080a23⟩,
  ⟨528, 3232, 4352, 0x1d9e6e, 0x400000, 0x0, 0x0, 0x12815eb0dd, 0x410d0000⟩,
  ⟨576, 2752, 4352, 0x199e66, 0x400000, 0x0, 0x0, 0x10809a729d, 0x4118c200⟩,
  ⟨592, 3808, 4416, 0x199e66, 0x440008, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨1024, 2304, 4096, 0x226191, 0x440008, 0x0, 0xa199f88e, 0x468940d8338, 0x0⟩,
  ⟨1025, 2528, 4098, 0x666191, 0x8, 0x0, 0x578108e24a, 0x4004094d23, 0x0⟩,
  ⟨1032, 3968, 4098, 0x226191, 0x8, 0x0, 0x4a89345894, 0x22c2063160889, 0x0⟩,
  ⟨1040, 3360, 4352, 0x266199, 0x400000, 0x0, 0x1000928c4c8d6, 0x1101010fda92, 0x0⟩,
  ⟨1088, 2880, 4352, 0x226191, 0x400000, 0x0, 0x3408e19842, 0x1000200c19b2, 0x0⟩,
  ⟨1104, 3936, 4416, 0x226191, 0x440008, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨2048, 2560, 4096, 0x8888, 0x81100, 0x0, 0x2c700e78a7fab, 0x0, 0x0⟩,
  ⟨2049, 2784, 4098, 0x89888, 0x100, 0x0, 0x4e256a4c92f8, 0x0, 0x0⟩,
  ⟨2052, 3904, 4098, 0x8888, 0x100, 0x0, 0x3315b75497d91, 0x0, 0x0⟩,
  ⟨2064, 3616, 4352, 0x9988, 0x80000, 0x0, 0xc8096c96a, 0x0, 0x0⟩,
  ⟨2304, 2944, 4352, 0x8888, 0x80000, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨2320, 4000, 4416, 0x8888, 0x81100, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4096, 3072, 4096, 0x0, 0x7, 0x8a010024bffff, 0x0, 0x0, 0x0⟩,
  ⟨4097, 3296, 4098, 0x6, 0x1, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4098, 3872, 4098, 0x0, 0x1, 0x1529c4ffbd27fd, 0x0, 0x0, 0x0⟩,
  ⟨4160, 3648, 4352, 0x3, 0x4, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4352, 3456, 4352, 0x0, 0x4, 0x31cfff9fffbff, 0x0, 0x0, 0x0⟩,
  ⟨4416, 4032, 4416, 0x0, 0x7, 0x25fdf580f996d, 0x0, 0x0, 0x0⟩
]
    pcs := pack5
    num := 53
    attNum := 53 }

set_option maxHeartbeats 1000000 in
private theorem shape5 : shapeOK 5 data5 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered5 : isSorted data5.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_5 : seedValid 5 data5 0 53 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds5 : ∀ j < data5.num,
    coneOK 5 (data5.pcs.get j) = true ∧ checkedBans (data5.pcs.get j) = true ∧
      (j < data5.attNum → attendAll (data5.pcs.get j) = true) :=
  @seed_sound 5 data5 seed0_5

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_5 : allRange (rowValid data5) data5.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_5 : allRange (rowValid data5) data5.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_5 : allRange (rowValid data5) data5.rs 32 16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_5 : allRange (step1 data5) data5.rs 0 48 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows5 : ∀ r ∈ data5.rs, rowValid data5 r = true :=
  allRange_sound (rowValid data5) data5.rs 48 (by decide) (allRange_join (rowValid data5) data5.rs 0 16 32 v0_5 (allRange_join (rowValid data5) data5.rs 16 16 16 v16_5 v32_5))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps5 : ∀ r ∈ data5.rs, step1 data5 r = true :=
  allRange_sound (step1 data5) data5.rs 48 (by decide) s0_5

private def pack6 : Packs :=
(.branch 73
(.branch 36
(.branch 18
(.branch 9
(.branch 4
(.leaf [⟨0x5210100a0, 0x3e6faba9a9, 0x375b4, 0x15494513⟩, ⟨0x455458004, 0x4c8d36f6e2, 0x3e177f37, 0xf1d90583⟩, ⟨0x328000484, 0x7d0e335a9f, 0x3d5ca, 0x15098707⟩, ⟨0x2d0002012, 0x35fa3d5b8b, 0x2ef35, 0x11091563⟩])
(.leaf [⟨0x4c4600010, 0x4b575df395, 0x1c62f6, 0x5b090543⟩, ⟨0xbe000004, 0x6e6fa798ee, 0x1b86b2, 0x5d090507⟩, ⟨0xb9801010, 0x6fcc44ab77, 0x1ab39a, 0x5b090d07⟩, ⟨0x545202002, 0x477eddd444, 0xfaee4d, 0xd3090723⟩, ⟨0x584c04100, 0x4fd5add397, 0xd43c74, 0x5b491503⟩]))
(.branch 4
(.leaf [⟨0x660004410, 0x46bd35ac3c, 0x1e8d72, 0x11294507⟩, ⟨0x390800140, 0x2ecfee5b8a, 0x35fae, 0x51092543⟩, ⟨0x514010402, 0x3d8a2aaf5e, 0x2ff7f, 0x91298583⟩, ⟨0x4a2c01001, 0x56f4c4feb5, 0x17d2e2, 0x3b091507⟩])
(.leaf [⟨0x268020011, 0x3a548aedd9, 0x3df7a, 0x91290587⟩, ⟨0x319530820, 0x2d8fea7b4e, 0x3d68989b, 0x1f1f0d0b⟩, ⟨0x1a0082201, 0x7d16d15a5f, 0x1e88cc, 0x11190f13⟩, ⟨0xd200b000, 0x54b5d67e73, 0x1c528b, 0x130d0f03⟩, ⟨0x590008220, 0x567d879ca3, 0x3eb66, 0x11291543⟩])))
(.branch 9
(.branch 4
(.leaf [⟨0x13c800400, 0x4dcec53b67, 0x1c53d3, 0x97090d03⟩, ⟨0x580e01000, 0x792ed6e45f, 0x352d3, 0x1f090d03⟩, ⟨0x32a238000, 0x587efb16bd, 0x6a1174c, 0x1f3b0503⟩, ⟨0x328020201, 0x3fcb475b97, 0x35374, 0x13294513⟩])
(.leaf [⟨0x650008c00, 0x5cced0ceab, 0x3dd5f, 0x11298d03⟩, ⟨0x25984c000, 0x55f5ddf2f2, 0xf5174c, 0x1f3b0503⟩, ⟨0x1a9894400, 0x774c37558f, 0x370d55a3, 0x3d5d0d03⟩, ⟨0x1c4108080, 0x7ceaaf286f, 0x1f0673, 0x194b0d03⟩, ⟨0x194402200, 0x3f4ff15d8b, 0x14654c, 0x35091703⟩]))
(.branch 4
(.leaf [⟨0x2a8c34b10, 0x28daca917c, 0x7c3e27ed7d, 0xd3cbe523⟩, ⟨0x466004008, 0x287be6bd7a, 0x2ed76, 0x71490543⟩, ⟨0x640240402, 0x4477def771, 0x1c555b, 0x15290d0b⟩, ⟨0x549411001, 0x79512a1dbd, 0xbdaf2e, 0x9d192543⟩])
(.leaf [⟨0x154402008, 0x578c87e5eb, 0x1a859a, 0x55090d07⟩, ⟨0x192a8e500, 0x66fdbfd48e, 0xb862cc539, 0x5b1f9703⟩, ⟨0xb4a42040, 0x5cbeef427d, 0x5c1a363, 0x1f29150b⟩, ⟨0x170001440, 0x564a462fab, 0x2fd3e, 0x11099543⟩, ⟨0x192d90082, 0x3d8f33ab4e, 0x1c56baf1a, 0x9d9d0d07⟩]))))
(.branch 18
(.branch 9
(.branch 4
(.leaf [⟨0x3600200c0, 0x27f39ef372, 0x2fc4e, 0x110b0743⟩, ⟨0x704c10401, 0x3db92e957e, 0x7155f1a, 0xb5190d07⟩, ⟨0x710000406, 0x396ed56e43, 0x3ebd7, 0x11098587⟩, ⟨0x710020104, 0x69d63a9757, 0x3dd1d, 0x11190d23⟩])
(.leaf [⟨0x646400088, 0x297efa627d, 0xd43a8a, 0x3d090707⟩, ⟨0x690840002, 0x3f54ecec55, 0x2efee, 0x91290543⟩, ⟨0x437000004, 0x5ef5d792b3, 0x3d6ba, 0x9d090507⟩, ⟨0x4c2080082, 0x2e74cbdaf1, 0x2f25d, 0x130b0d23⟩, ⟨0x131d84840, 0x5ccec4bfd5, 0x146a9c5da, 0x3d9d0d07⟩]))
(.branch 4
(.leaf [⟨0x158680008, 0x6e5753bb71, 0x1abc8a, 0x5d0b0507⟩, ⟨0x32a820001, 0x29acf8e66a, 0xe2df97, 0xf10d0583⟩, ⟨0x2a2140084, 0x685346ff56, 0x1be95d, 0x51390d23⟩, ⟨0x682004202, 0x2f66fb12d5, 0x2fbfa, 0x31898507⟩])
(.leaf [⟨0xb0880840, 0x4f4f47bd95, 0x3e55b, 0x15290d0b⟩, ⟨0xb2111000, 0x56bdf5ad8c, 0x1c5f0c, 0x911b1503⟩, ⟨0x312c00440, 0x57e6de626a, 0x1baf5a, 0xb5090d07⟩, ⟨0x1ad01c000, 0x55fc9d6c6b, 0xd4b577, 0x1fe90503⟩, ⟨0x272002008, 0x2b8d9aefd3, 0x35e4c, 0x13090713⟩])))
(.branch 9
(.branch 4
(.leaf [⟨0x135802000, 0x14ac96edcb, 0x1f077f, 0xb9098503⟩, ⟨0x2b2802000, 0x7ceed692bb, 0x2fcfc, 0x99091503⟩, ⟨0x231052000, 0x7bb5ba227b, 0x3d6bb, 0x198d0d03⟩, ⟨0x540280108, 0x29ccdef772, 0x2e39b, 0x13490d0b⟩])
(.leaf [⟨0x494c00210, 0x27a37e6055, 0xf45cbd, 0x75098523⟩, ⟨0x27b000000, 0x4769d795f4, 0x1b8a7a, 0x97090503⟩, ⟨0x4e2001080, 0x7b4c296ccf, 0x3dde3, 0x91091d03⟩, ⟨0x524020084, 0x5e4f6bad9d, 0x2f772, 0x19294507⟩, ⟨0x29a220104, 0x3c6bf694be, 0x7a3159f, 0x57490d83⟩]))
(.branch 5
(.leaf [⟨0x29a800100, 0x5ff3ce348d, 0x2e379, 0xb3090703⟩, ⟨0x530001208, 0x584ec56feb, 0x35eea, 0x11092d07⟩, ⟨0x167124001, 0x794ed5d48f, 0x3519f332, 0xd95b0507⟩, ⟨0x4a2bc0000, 0x296f37ecca, 0xdf9b3a, 0xb39d0503⟩, ⟨0x534000208, 0x7b35d0a47b, 0x147cfe, 0x19098543⟩])
(.leaf [⟨0x1701a0000, 0x3dd6c97363, 0x2fd61, 0x113b0503⟩, ⟨0x1b8001200, 0x674f3bd913, 0x147cbe, 0x1509c503⟩, ⟨0x611a80802, 0x3b39e51dbd, 0x51aa69a, 0x3d0d0d07⟩, ⟨0x320900480, 0x5dba5212ee, 0x3d7cb, 0x19890f03⟩, ⟨0x29b01c400, 0x39fac4a173, 0x30aa9be3, 0x37b90d03⟩])))))
(.branch 36
(.branch 18
(.branch 9
(.branch 4
(.leaf [⟨0x466200008, 0x2c4daa7f03, 0x18766f, 0x3b090583⟩, ⟨0x580009005, 0x66fce6957e, 0x2e52a, 0x110d1527⟩, ⟨0x33800000c, 0x665747da26, 0x1f50ec, 0x19090533⟩, ⟨0xf0180800, 0x6bfe3e16d5, 0x146f56, 0x112d4503⟩])
(.leaf [⟨0x6c0440001, 0x598f7be48d, 0x3ddea, 0x91290507⟩, ⟨0x2d0040042, 0x5da368ae65, 0x1ee157, 0x11290587⟩, ⟨0x23b000200, 0x292fbf9daa, 0x1c6651, 0x1f090703⟩, ⟨0x1a0211040, 0x7b4c8725bd, 0x18739b, 0x13490d0b⟩, ⟨0x1ac200200, 0x1b3ec5c4bd, 0x1afb89, 0x73090703⟩]))
(.branch 4
(.leaf [⟨0x701a00101, 0x4ef5b8d467, 0xc2e2a6, 0x57091543⟩, ⟨0x452080402, 0x7d8f3eb4a6, 0x2f36d, 0x13292523⟩, ⟨0x4e6200000, 0x7af7bb348c, 0x35e7d, 0xb3090503⟩, ⟨0x330032000, 0x796b5723bc, 0x37a73, 0x114b0d03⟩])
(.leaf [⟨0x296514002, 0x7bb55ac257, 0x7cbd88b, 0xb51f050b⟩, ⟨0x330802008, 0x57e17b242f, 0x1bd18e, 0x51090743⟩, ⟨0x7c270000, 0x545df5cdb9, 0x7157c54, 0xd51f0503⟩, ⟨0x330900008, 0x5726c4efea, 0x35f52, 0x310d0507⟩, ⟨0x6a0004a00, 0x693df55273, 0x147c7e, 0x110bc503⟩])))
(.branch 9
(.branch 4
(.leaf [⟨0x29a000202, 0x7b775f3265, 0x377a3, 0x5909150b⟩, ⟨0x463201000, 0x7d6ede025a, 0x3dbf3, 0xf1090d03⟩, ⟨0xf2101000, 0x5ed7893275, 0x17717e, 0x31894503⟩, ⟨0x388400280, 0x7d2fa716ea, 0x3e5b7, 0x5509c503⟩])
(.leaf [⟨0x7c220800, 0x3b33e97275, 0xf8546f, 0x37298503⟩, ⟨0x1d0082002, 0x78779f5ad1, 0x1a8e5d, 0x110b0d23⟩, ⟨0x610860100, 0x59177b7029, 0x1f0bf5, 0x31c92503⟩, ⟨0x525234001, 0x2d8c2bdbce, 0x7aea5e3, 0x3d9d050b⟩, ⟨0x250062002, 0x3da3a913ee, 0x147e7c, 0x118b8513⟩]))
(.branch 4
(.leaf [⟨0x388a00002, 0x4c6ff6b4a6, 0x1c5c7b, 0xd309050b⟩, ⟨0x515800100, 0x199cf9fb4a, 0x3ddc9, 0xd3090703⟩, ⟨0x2b3900000, 0x3a535fed15, 0xf703bd, 0xd3290503⟩, ⟨0x29a85a004, 0x27b9e59b7e, 0x18529e524, 0x1f5d1513⟩])
(.leaf [⟨0x1dc400400, 0x65f95cc95e, 0xb87acc, 0x3b091503⟩, ⟨0x310128200, 0x79b5ba529f, 0x2e5cb, 0x118f0d03⟩, ⟨0x4b0011800, 0x57f93d6ca5, 0x2eea5, 0x110d3503⟩, ⟨0x31982cb08, 0x6e8fe9ab4e, 0xd4b5a78cc, 0x1fd91f13⟩, ⟨0x3a8a00000, 0x5d26337e9d, 0x2fcca, 0x1f090503⟩]))))
(.branch 18
(.branch 9
(.branch 4
(.leaf [⟨0x5500a8000, 0x5ccec7a5e5, 0x2fd2a, 0x113d0503⟩, ⟨0x7e020000, 0x3f73d4d474, 0x178e8f, 0x97890503⟩, ⟨0x311908000, 0x156af57d9c, 0x3d3e1, 0x931b0503⟩, ⟨0x3a8000084, 0x4a4de6ecd4, 0x3eabf, 0x15098583⟩])
(.leaf [⟨0x34000200b, 0x69ddb9d00a, 0x1ee29f, 0x1109078f⟩, ⟨0xb0082014, 0x6bfdbdc48e, 0x18525c, 0x110b071b⟩, ⟨0x388e00000, 0x78f48aa14f, 0x2ed4b, 0x7b090503⟩, ⟨0x662000088, 0x39d658da57, 0x1b8bf5, 0x91094523⟩, ⟨0x3c0108001, 0x792e7712bc, 0x35eb5, 0x114d0523⟩]))
(.branch 4
(.leaf [⟨0x7580a010, 0x5fe3973011, 0x7d755ce, 0x75890743⟩, ⟨0x6c0000013, 0x4dacf2a4f9, 0x3dcee, 0x1109056b⟩, ⟨0x660000411, 0x590e7b242f, 0x1f0a7b, 0x1109078b⟩, ⟨0x3a0900001, 0x776fc5e484, 0x3eba5, 0x51190523⟩])
(.leaf [⟨0x1e4002001, 0x2766d5d257, 0x1bd1e6, 0x91091543⟩, ⟨0x580280104, 0x3daff6f256, 0x3d29a, 0x130d0d07⟩, ⟨0x156402008, 0x2ef7fb326c, 0x17d6ae, 0x3d092543⟩, ⟨0xbe000004, 0x3d3b3fab4e, 0x185c52, 0x57090507⟩, ⟨0x530880008, 0x73325ca6f5, 0x2efed, 0x91290523⟩])))
(.branch 9
(.branch 4
(.leaf [⟨0x380e02000, 0x3bf4c694b7, 0x3d351, 0x37090703⟩, ⟨0x511080006, 0x333ecee579, 0x1e82aa, 0x130d0527⟩, ⟨0xe6802001, 0x5ef7cf92b5, 0xa3baa2, 0x3d091507⟩, ⟨0x4c2080082, 0x76ead2a277, 0x2eb8d, 0x31490723⟩])
(.leaf [⟨0x740000501, 0x6e62e6362e, 0x2efaf, 0x11096583⟩, ⟨0x495400210, 0x267edfeb51, 0x1e96a6, 0x1f091543⟩, ⟨0x25272530e, 0x3b785fc98b, 0x2ec5654ebd4, 0x576d6797⟩, ⟨0x380e02000, 0x3ff2535a5f, 0x35351, 0x37090703⟩, ⟨0x398008004, 0x476ed512a7, 0x187bca, 0x910b0507⟩]))
(.branch 5
(.leaf [⟨0xee000080, 0x3daa56fe66, 0x147299, 0x1f090703⟩, ⟨0x6a0040084, 0x4c9cb35e5a, 0x3dd7d, 0x11298523⟩, ⟨0x236928010, 0x327b5fed51, 0x6a9dba5, 0x3d790523⟩, ⟨0x238040600, 0x4f6f2f9016, 0x1a8c73, 0x510b4d03⟩, ⟨0x45d055500, 0x8709f9573, 0xbc65e95de, 0xd52fcd03⟩])
(.leaf [⟨0x584a00100, 0x6abdba227b, 0x1c67ac, 0x79091503⟩, ⟨0x58584c000, 0x573edfe255, 0xbd5791, 0x3d4f0503⟩, ⟨0xb88c0000, 0x17fc5f5b8b, 0x2f7a6, 0x59590503⟩, ⟨0x720220004, 0x272873c3ee, 0x1770b7, 0x15490583⟩, ⟨0x3c0308000, 0x1522735b8f, 0x1f50b9, 0x158b0503⟩]))))))


private def data6 : Data :=
  { triplePts := 4064
    actions := [(0xab8967543210, 0xcab7698452310), (0xba7698543210, 0xc97b6a8543201), (0xab6789543210, 0xc79a8b6452301)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7, 0x2000000000000000000000000000000000, 0x102000000800000000000000000108000000, 0x542000000884014001060010100909904002, 0x7572b04859f491568346cc58752b499c51f2⟩,
  ⟨1, 224, 2, 0x6, 0x1, 0x0, 0x801104000, 0x10000008080000498c51f2, 0x204000800c0090c34a5022062fef77bed5f⟩,
  ⟨2, 800, 2, 0x0, 0x1, 0x8100000, 0x1105062, 0x440602a77b71579, 0x40000000400000248a59348f96b7f1bf3d⟩,
  ⟨4, 1344, 8, 0x5, 0x2, 0x0, 0x80447a, 0x100000000058440edc3ff4dc, 0x8082801800045e33adfbddef66d84b⟩,
  ⟨8, 2688, 8, 0x0, 0x2, 0x100000062, 0x100a0694513f, 0x19180002294c0d4ec64ffffd, 0x8012000801149eb3fdffdd6467f6ce⟩,
  ⟨12, 4032, 12, 0x0, 0x7, 0x100000000000000000000000000000100020, 0x40000000004000000000010400002800138, 0x242000051400004000808400424800bb49c, 0x30080008126090021441c1281cad420629008⟩,
  ⟨16, 1056, 32, 0x5, 0x2, 0x0, 0x400000008000000000044000200501c18c, 0x280800151964004c2b363c36801, 0x80054050400060882ae291bf8f2150ad75f4⟩,
  ⟨24, 3744, 36, 0x5, 0x2, 0x0, 0x54904132, 0xa08000a042080c0146c64a4bf1, 0x2050000020044207412a32e01d5600642c0⟩,
  ⟨32, 2080, 32, 0x0, 0x2, 0x4000000080000000000040000000000409f, 0x20000003201004810000041020614b5f44, 0x4004060080040751063127ab308738003, 0x32109026231a800850a7fa038b1808a1⟩,
  ⟨36, 3424, 36, 0x0, 0x2, 0x100004123, 0x11040004100a42006532, 0x2000000000028002000a53a2546041f944c, 0x1002a58039061a801130a7384102428009⟩,
  ⟨64, 576, 256, 0x3, 0x4, 0x0, 0x1000100001ea16f92cc, 0x41042110d66307f89159b02803, 0x181124a500a62ef921721b8982c30⟩,
  ⟨80, 1632, 288, 0x7, 0x0, 0x0, 0x1000000001000008029918e, 0x4020004200001010c18cd8cc5c40930cc, 0x80000002032230183101978ee510092608⟩,
  ⟨96, 2656, 288, 0x3, 0x0, 0x0, 0xaa1c304b4, 0x10010044c200d0a6dd49c67002d, 0x4a0000000082102268ad0a8022a28⟩,
  ⟨128, 2112, 2048, 0x7, 0x0, 0x0, 0x1000010000979654dda00, 0x800000000200002910144116fabb71b0eb03, 0x400040000100088080085f899c2b371d5d73⟩,
  ⟨130, 2912, 2049, 0x7, 0x0, 0x0, 0x1600201dc4030c0446c02, 0x800210a1b08a980e862b4c4040740, 0x10906000004a030890101008404408f04⟩,
  ⟨144, 3168, 2080, 0x7, 0x0, 0x0, 0x10000000200400b108191b082, 0x1806458c44b12a7c39ebd, 0x802000040040389381880032259e3c⟩,
  ⟨256, 384, 256, 0x0, 0x4, 0x4000000000000000a0822fed9, 0x2004004a01004004001e6199bc449c5c5, 0x814204a0010148355003173a032a51c102, 0x100000200480208421a02350380934⟩,
  ⟨272, 1440, 288, 0x4, 0x0, 0x0, 0x10000010001200714e9085f3a0a6, 0x20000000091000000822022c54a82844194ed, 0x1000000080021809000228224⟩,
  ⟨288, 2464, 288, 0x0, 0x0, 0x1000010187c390, 0xa08045c90f1cb67d0, 0x40002000000002180b105fe5884d9400, 0x400000100000009400080c1002a8a00⟩,
  ⟨320, 960, 320, 0x0, 0x7, 0x102c8410d, 0xa30225a91ee85e4, 0x2000001011183b825845844c30ed, 0x200001104a28075100a0020⟩,
  ⟨336, 2016, 352, 0x5, 0x2, 0x0, 0x50000400d0220080208084, 0x10000041120008212a810c00800840010cc, 0x8800012408000018300002800000000000⟩,
  ⟨352, 3040, 352, 0x0, 0x2, 0x4000000800000000000000000007804480, 0x200000000020908421091c20480, 0x2004c0082200500406090b08484484440000, 0x4022400000040010000805000020000⟩,
  ⟨384, 2496, 2304, 0x7, 0x0, 0x0, 0x0, 0x804000802008044d822201187f, 0x84000808010300a35⟩,
  ⟨400, 3552, 2336, 0x7, 0x0, 0x0, 0x0, 0x2000101004000802000044e020001102d, 0x100000008000280000800000200224⟩,
  ⟨512, 1152, 2048, 0x6, 0x0, 0x0, 0x20008004012040ac118003ca197eab454e89, 0x40000020004ea64070102101c29933722302, 0x28100000000080405800800810082137⟩,
  ⟨514, 1952, 2049, 0x6, 0x0, 0x0, 0x800400001108013100844bdc00048044084a, 0x4e0001b2e28082dccab200480260048, 0x80008a60200042000880100000000002804⟩,
  ⟨544, 3232, 2080, 0x6, 0x0, 0x0, 0x1000003100c8b074d12a3915ea3, 0x30000220804400828b0222bf61434142f, 0x1000009000002a25⟩,
  ⟨576, 1728, 2304, 0x6, 0x0, 0x0, 0x40000040210208a082020d451221d31622, 0x402a0083420889035521837, 0x808010020a30⟩,
  ⟨608, 3808, 2336, 0x6, 0x0, 0x0, 0x4080100020000204451231810620, 0x100000040400010000c0820202d9014000025, 0x808000000a20⟩,
  ⟨640, 3264, 3072, 0x6, 0x1, 0x0, 0x500000001010011002b105070804c0408, 0x8100120082000121008a242f1046aa7c8, 0x802000000202090000000c004080300⟩,
  ⟨642, 4064, 3073, 0x6, 0x1, 0x0, 0x200000008b000001000000110000000000000, 0x188140900112a24000100a8000480040040, 0x9260200002000810100000400000000⟩,
  ⟨1024, 2304, 2048, 0x1, 0x0, 0x0, 0x400010002f40694e9f603899d0c2ad545, 0x8240208044870520300802a10024b03, 0x0⟩,
  ⟨1025, 2528, 2049, 0x1, 0x0, 0x0, 0x2004012a4263e38fc2080050d1a90a8, 0x88120830410002080421e008010100802a4, 0x0⟩,
  ⟨1040, 3360, 2080, 0x1, 0x0, 0x0, 0x430e0018018889abe13828f11c, 0x2602040200c2cd080080e440082955, 0x0⟩,
  ⟨1088, 2880, 2304, 0x1, 0x0, 0x0, 0x207098500c0832380a03411d0, 0x13200000088c0d074000080042c28d3, 0x0⟩,
  ⟨1104, 3936, 2336, 0x1, 0x0, 0x0, 0x4001006000530b0400000080220000281100, 0x102bb20000028182801000008040082040, 0x0⟩,
  ⟨1536, 3456, 2176, 0x3, 0x4, 0x0, 0x13002210080910b0be5ce1, 0x8c060122080b8142a0bf7, 0x0⟩,
  ⟨1600, 4032, 2432, 0x3, 0x4, 0x0, 0x400000010004008000010800101000, 0x809000000488c0601400008004000813, 0x0⟩,
  ⟨2048, 1536, 2048, 0x0, 0x0, 0x88400440042600bfffef020bcae, 0x112905700890cac81a177a088ff0e668f85, 0x0, 0x0⟩,
  ⟨2049, 1760, 2049, 0x0, 0x0, 0x5080000d9bf7d393575d96ae, 0x959d220104c06e1a3ca2aac3061cb2a1, 0x0, 0x0⟩,
  ⟨2080, 3616, 2080, 0x0, 0x0, 0x1292b4dfc90035b5bfcd12, 0x8001e001102a5788c4780c2b8105a5d52, 0x0, 0x0⟩,
  ⟨2176, 3648, 2176, 0x0, 0x4, 0x22060f81aa0a8957b8bb71b1, 0x880000206180208d068322048fb52183ba3, 0x0, 0x0⟩,
  ⟨2304, 1920, 2304, 0x0, 0x0, 0x400000009000bf1a7c05d8bc5bbbb7bd2, 0xa204110208c84300000ee0503a23d2, 0x0, 0x0⟩,
  ⟨2336, 4000, 2336, 0x0, 0x0, 0x8040000000510d331082d0480005b1ab4910, 0x4010882004502004002000002a0100a0150, 0x0, 0x0⟩,
  ⟨2432, 4032, 2432, 0x0, 0x4, 0x4026040428d20ad00800489003ab31010, 0x20022a0008c0008a04008000c8810100202, 0x0, 0x0⟩,
  ⟨3072, 3840, 3072, 0x0, 0x1, 0x1204206301c0bbf5792cfc4040e, 0x112004081b67a2eed41c16a4a5, 0x0, 0x0⟩,
  ⟨3073, 4064, 3073, 0x0, 0x1, 0x22002000cff205010211e0b3450520700040c, 0x14080560d620020402a1a2c208040041080a0, 0x0, 0x0⟩,
  ⟨4096, 3072, 4096, 0x0, 0x7, 0xba7ff7009d0acc6e4b6620eee8f820bafe, 0x0, 0x0, 0x0⟩,
  ⟨4097, 3296, 4098, 0x6, 0x1, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4098, 3872, 4098, 0x0, 0x1, 0x10705d0d067c97148d5702a02cea23abb9335, 0x0, 0x0, 0x0⟩,
  ⟨4160, 3648, 4352, 0x3, 0x4, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨4352, 3456, 4352, 0x0, 0x4, 0x4001014b02103625ef9bb7baea5fb75cffff, 0x0, 0x0, 0x0⟩,
  ⟨4416, 4032, 4416, 0x0, 0x7, 0x4982000802102060209e17b060590748058d, 0x0, 0x0, 0x0⟩
]
    pcs := pack6
    num := 146
    attNum := 146 }

set_option maxHeartbeats 1000000 in
private theorem shape6 : shapeOK 6 data6 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered6 : isSorted data6.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_6 : seedValid 6 data6 0 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed64_6 : seedValid 6 data6 64 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed128_6 : seedValid 6 data6 128 18 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds6 : ∀ j < data6.num,
    coneOK 6 (data6.pcs.get j) = true ∧ checkedBans (data6.pcs.get j) = true ∧
      (j < data6.attNum → attendAll (data6.pcs.get j) = true) :=
  @seed_sound 6 data6 (@seed_join 6 data6 0 64 82 seed0_6 (@seed_join 6 data6 64 64 18 seed64_6 seed128_6))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_6 : allRange (rowValid data6) data6.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_6 : allRange (rowValid data6) data6.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_6 : allRange (rowValid data6) data6.rs 32 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v48_6 : allRange (rowValid data6) data6.rs 48 5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_6 : allRange (step1 data6) data6.rs 0 45 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s45_6 : allRange (step1 data6) data6.rs 45 4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s49_6 : allRange (step1 data6) data6.rs 49 4 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows6 : ∀ r ∈ data6.rs, rowValid data6 r = true :=
  allRange_sound (rowValid data6) data6.rs 53 (by decide) (allRange_join (rowValid data6) data6.rs 0 32 21 (allRange_join (rowValid data6) data6.rs 0 16 16 v0_6 v16_6) (allRange_join (rowValid data6) data6.rs 32 16 5 v32_6 v48_6))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps6 : ∀ r ∈ data6.rs, step1 data6 r = true :=
  allRange_sound (step1 data6) data6.rs 53 (by decide) (allRange_join (step1 data6) data6.rs 0 45 8 s0_6 (allRange_join (step1 data6) data6.rs 45 4 4 s45_6 s49_6))

private def pack7 : Packs :=
(.branch 52
(.branch 26
(.branch 13
(.branch 6
(.leaf [⟨0x5808000a2, 0x11ba66f8f9d5, 0x2e7b2, 0x19094547⟩, ⟨0x190212022, 0x1a435f4eade9, 0x1f2c57, 0x15490787⟩, ⟨0x516804108, 0xedf375d4275, 0x61da29c, 0x1f0d0d13⟩, ⟨0x251700820, 0x9e57e3f166a, 0x51bd724, 0xb9191513⟩, ⟨0x328010401, 0xe743dd99b44, 0x1b844e, 0x150b0743⟩, ⟨0x510280504, 0x13fd932ae66f, 0xa3290d, 0x15191723⟩])
(.leaf [⟨0x2a8040201, 0xc99babde579, 0x18555e, 0x15290d43⟩, ⟨0x590080104, 0x1627370d1875, 0x185f72, 0x11294507⟩, ⟨0x130110420, 0x173f91aabc57, 0x1c5f0b, 0x1199070b⟩, ⟨0x380300104, 0xfa9321d8c29, 0x177f6d, 0x91292523⟩, ⟨0x6a0240084, 0x98af18577f5, 0xa3e54f, 0x15290783⟩, ⟨0x239800800, 0x14f51ea7bda2, 0x14747f, 0x97098503⟩, ⟨0xd4744000, 0x185c294e205f, 0x7d7d5ee, 0xb5e90503⟩]))
(.branch 6
(.leaf [⟨0x4308c0400, 0xedc7e594f0d, 0x1c667b, 0x198b0d03⟩, ⟨0x290900900, 0x1ec222f71483, 0x1eebb7, 0x3149c503⟩, ⟨0x1ce004100, 0xe2d3d7d197e, 0xd4628d, 0x570b2503⟩, ⟨0x492080202, 0x8cb9c4777f5, 0x178abc, 0x310d8513⟩, ⟨0x252702008, 0x8d6735973f5, 0x5e2b31f, 0x3b190d83⟩, ⟨0x5800101a0, 0xed50fc267e5, 0x1875f6, 0x110dc543⟩])
(.leaf [⟨0x7e000008, 0x1eb57ac66b8b, 0x3d45c, 0x1f090513⟩, ⟨0xec000880, 0xc0c6759a2a5, 0x177bee, 0xb1096503⟩, ⟨0x2b0842000, 0x1dde756ee48c, 0x37bd4, 0x910d1503⟩, ⟨0x692c80000, 0xb566f4d53e6, 0xc3d2fc, 0x9b190503⟩, ⟨0x492a80100, 0x117bb94b7275, 0xa3d6a3, 0x3d190d03⟩, ⟨0x151100120, 0x1dd5353aae73, 0x3d68c, 0x190d0713⟩, ⟨0x194012100, 0x11fb916b5277, 0x1c5f2c, 0x91193503⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x77148200, 0xe1fd5c2f784, 0x6a55b89, 0x376b0703⟩, ⟨0x230140208, 0xfe3e955aeae, 0x18799c, 0x11590d13⟩, ⟨0x432011008, 0x119ce9f7a6ae, 0x187d0a, 0x51190707⟩, ⟨0x390908000, 0xa5c6f90dece, 0x1f0ab2, 0x154d0503⟩, ⟨0x328ca4000, 0x1c886ef42c9c, 0x6bf23ee, 0x57e90503⟩, ⟨0x436820000, 0x179bd1c8efa3, 0x2f6aa, 0x3d0d0503⟩])
(.leaf [⟨0x29a400200, 0x1357ea2fd47e, 0x35ccb, 0x5b090d03⟩, ⟨0x496804002, 0x17cba2fce4cd, 0x1be653, 0x5b0d050b⟩, ⟨0x158001108, 0xee754e8fbce, 0x18539c, 0x13094d13⟩, ⟨0x690000a02, 0x197af947791d, 0x146f32, 0x11095507⟩, ⟨0x433801000, 0x11bdba34eeab, 0x1c6ead, 0xb5092503⟩, ⟨0x2c2402080, 0x1f2854d8df4b, 0x1c569e, 0x1d094d03⟩, ⟨0x1e4006000, 0xb799955326f, 0x1f51d3, 0x910d0d03⟩]))
(.branch 6
(.leaf [⟨0x721010001, 0x164f9328f6f5, 0x1e8d7f, 0x31890583⟩, ⟨0x230802808, 0xf6a65f4a7ce, 0x3d73a, 0x19099507⟩, ⟨0x25200200a, 0x1d9dacf4e4ab, 0x1c631c, 0x1309151b⟩, ⟨0x611c00800, 0x15ac67b2afce, 0x18568c, 0x1f091503⟩, ⟨0x4632c6008, 0x9f83c4c6b41, 0x1afb963cb, 0x75cb070b⟩, ⟨0x472080008, 0xb4b9d4d7c44, 0x178ce7, 0x19190583⟩])
(.leaf [⟨0x6227a2a20, 0xac767054e0b, 0x6f5ebcd78e, 0x79ab4f43⟩, ⟨0x4700c0008, 0x8fa7b4f7935, 0x170eab, 0x112d050b⟩, ⟨0x700c2008, 0x13a7ee34bfaa, 0x3745e, 0x110f0d43⟩, ⟨0x194908000, 0x8bbe557bdb9, 0x18558c, 0x551b0503⟩, ⟨0x4504c0008, 0xbfb6621dc47, 0x18548b, 0x150f050b⟩, ⟨0x190111002, 0x1f14e1a8df5e, 0x37dfb, 0x11c9850b⟩, ⟨0x590411000, 0x15c5a2e467cd, 0x3ddce, 0x910b4503⟩]))))
(.branch 26
(.branch 13
(.branch 6
(.leaf [⟨0x434ae0002, 0x193abbdf147d, 0x28cca94b, 0x1f3b050b⟩, ⟨0x434040600, 0xfc4a9772277, 0x18576e, 0x19296503⟩, ⟨0x278040400, 0x167b9f2c185a, 0x185eb6, 0x15494503⟩, ⟨0x641640000, 0x1af2b9c5f915, 0x170bbc, 0xf1190503⟩, ⟨0x611010802, 0xbd8757a94f7, 0x1c5e9b, 0x910d0d0b⟩, ⟨0x610410808, 0x176262bec4be, 0x3d7cb, 0x1989070b⟩])
(.leaf [⟨0x74140008, 0xbc2eefd3da9, 0x2f74b, 0x192b050b⟩, ⟨0x3186b0000, 0x15e2f19e263d, 0x518e4af, 0x57ad0503⟩, ⟨0x4610c0080, 0x14ada32469c2, 0x3db7d, 0x31a92503⟩, ⟨0x643400080, 0xfc75628cdaf, 0x1e83e9, 0xb3090703⟩, ⟨0x1d4002100, 0x15add1702e65, 0x2ef71, 0x31094703⟩, ⟨0x436800400, 0x11dcbe3a7445, 0x1c655f, 0x3d098503⟩, ⟨0x2d2002100, 0x1c2935e7caca, 0x170fb3, 0x51094d03⟩]))
(.branch 6
(.leaf [⟨0x434050400, 0x1663f1a6e8fa, 0x3d4a3, 0x151d0d03⟩, ⟨0x390908000, 0x189bdacf44bd, 0x1e8c67, 0x13990503⟩, ⟨0x710400600, 0xb7b5c45590e, 0x187bdf, 0x91098d03⟩, ⟨0x351108000, 0xf798a75ccaf, 0x1c5c62, 0x131d0503⟩, ⟨0xd6500000, 0x1ed8f9532e75, 0x374ce, 0x1f490503⟩, ⟨0x73901000, 0x1e35ba88b035, 0x1bde6d, 0xb3292503⟩])
(.leaf [⟨0x15d400000, 0x189eecd7792a, 0x3eed1, 0x9f090503⟩, ⟨0x454664800, 0x14b46addebbc, 0x7bcb853, 0x9b1f0d03⟩, ⟨0x194012002, 0x11d2ee855d97, 0x3debb, 0x910d850b⟩, ⟨0xe8084800, 0x18b52a3779eb, 0x1b8533, 0x15590d03⟩, ⟨0x2d8000900, 0xae853b7c2fe, 0x187bf3, 0x91094d03⟩, ⟨0x530801400, 0x11bd85fce54b, 0x3dcbd, 0x1509a503⟩, ⟨0x4d0001900, 0xac757273bf4, 0x3eb0f, 0x11099703⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x611040006, 0x19de754efc8c, 0x1c569a, 0x190d050f⟩, ⟨0x434860000, 0x19df3546fc8b, 0x1c53d4, 0x931d0503⟩, ⟨0x270140400, 0x1675b9a9f274, 0x146f13, 0x111d0d03⟩, ⟨0x541401080, 0x12d5e26bbccd, 0x3ee4e, 0x93094703⟩, ⟨0x4e0001880, 0x1db938242b73, 0x3dd8f, 0x1109c703⟩, ⟨0x2ac944000, 0xf75a7288625, 0x7bab46e, 0x3d6b0503⟩])
(.leaf [⟨0x5c4208000, 0x1156e026bdba, 0x1f0bef, 0xb1890503⟩, ⟨0x25a400400, 0x12dece59f29d, 0x3ee56, 0x97094503⟩, ⟨0x610040700, 0x1ad4b17cacfd, 0x3e87b, 0x11198f03⟩, ⟨0x660000c80, 0x1409d3319a7e, 0x1a8f35, 0x11097503⟩, ⟨0x496800100, 0x136b488252be, 0x1c5ed3, 0x9d090d03⟩, ⟨0x721a00000, 0x8d730fd3c25, 0x1bd056, 0x57090503⟩, ⟨0x561080001, 0x19b0bd331a7b, 0x146faa, 0x51290507⟩]))
(.branch 6
(.leaf [⟨0x278060000, 0x14a7a7a6b9f2, 0x187ad7, 0x198d0503⟩, ⟨0x652000500, 0x1ce5026bd366, 0x35fab, 0x51092d03⟩, ⟨0x780000380, 0x9e97041527b, 0x1c6a7d, 0x1109a703⟩, ⟨0x171082000, 0xfebd62b1855, 0x147de5, 0x91192503⟩, ⟨0x4d6008000, 0x9de454efd8c, 0x1c6a71, 0x530b0503⟩, ⟨0xb2a4f400, 0x15a0178747f5, 0xbc2c4a9af, 0x571fe503⟩])
(.leaf [⟨0x613000300, 0x12f7b82cf015, 0x177d5e, 0x71094d03⟩, ⟨0x594800100, 0xe1eb77d5951, 0x185e6e, 0x33094503⟩, ⟨0x23b804000, 0x17f66b5a1ab7, 0xc2b471, 0x5f0b0503⟩, ⟨0x19c4d0000, 0xcd73a3a74b5, 0x51fe366, 0xd3790503⟩, ⟨0x437000200, 0x1a3a5af0f5cd, 0x170576, 0x75094503⟩, ⟨0x1a4b258a6, 0x1ca01a254d9d, 0x1aff8dea5f7b, 0xd3adb5ab⟩, ⟨0x4c345b080, 0x1e2c46938b4a, 0xded657cce, 0x3bcd4f03⟩])))))


private def data7 : Data :=
  { triplePts := 4064
    actions := [(0xab9876543210, 0xdebc9a875643210), (0xba8976543210, 0xcbeda9786534210), (0xab8976543210, 0xbcde9a785634210), (0x98ba76543210, 0xecdb87a94365120), (0x89ba76543210, 0xcebd78a93465120), (0x98ab76543210, 0xdbec879a4356120), (0x89ab76543210, 0xbdce789a3456120), (0xba9867543210, 0xedcb6543a987210), (0xab9867543210, 0xdebc56439a87210), (0xba8967543210, 0xcbed6534a978210), (0xab8967543210, 0xbcde56349a78210), (0x98ba67543210, 0xecdb436587a9120), (0x89ba67543210, 0xcebd346578a9120), (0x98ab67543210, 0xdbec4356879a120), (0x89ab67543210, 0xbdce3456789a120), (0xba7698543210, 0xa965ed84cb73201), (0xab7698543210, 0x9a56de84bc73201), (0xba6798543210, 0x65a9ed48cb37201), (0xab6798543210, 0x569ade48bc37201), (0x76ba98543210, 0xa69584ed73cb021), (0x67ba98543210, 0x6a5948ed37cb021), (0x76ab98543210, 0x95a684de73bc021), (0x67ab98543210, 0x596a48de37bc021), (0xba7689543210, 0xa965cb73ed84201), (0xab7689543210, 0x9a56bc73de84201), (0xba6789543210, 0x65a9cb37ed48201), (0xab6789543210, 0x569abc37de48201), (0x76ba89543210, 0xa69573cb84ed021), (0x67ba89543210, 0x6a5937cb48ed021), (0x76ab89543210, 0x95a673bc84de021)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x3fffffff, 0x40000000000000000000000000, 0xc1000000000000200000000000, 0xd1000801000810280044001000, 0xf9022801e0a8902c13c4ca980c⟩,
  ⟨1, 224, 2, 0x3fff8000, 0x7fff, 0x0, 0x10000004000000, 0x4442880c, 0x40000000200c21c284067ef⟩,
  ⟨2, 800, 4, 0x38787878, 0x787, 0x0, 0x40001804, 0x80888c6f, 0xa8020542697ba3b7e7⟩,
  ⟨4, 3104, 4, 0x0, 0x7878787, 0x1000000000000000040000800, 0x8000400100f, 0xc00abdaf, 0x801020013e43bbfddfb⟩,
  ⟨8, 320, 16384, 0x3ffe7ffe, 0x18001, 0x0, 0x400000a, 0x10800023c281d4, 0x110892120000061b6b96e32⟩,
  ⟨12, 3424, 16385, 0x3ffe7ffe, 0x18001, 0x0, 0x400000a, 0x80000015094a8181, 0x400080001061024bd1d0522⟩,
  ⟨16, 576, 16384, 0x39f9fff8, 0x6000001, 0x0, 0x0, 0x2002760770ae, 0x60080010191a3fa4c79⟩,
  ⟨20, 3680, 16385, 0x39f9fff8, 0x6000001, 0x0, 0x0, 0x8000461102805026, 0x3202c00093c023a44970⟩,
  ⟨32, 1088, 16384, 0x17d7ff85, 0x2, 0x0, 0x0, 0x804200002082a326b50a, 0x40000000000000531b1f3627b⟩,
  ⟨34, 1888, 16385, 0x17d7ff85, 0x2, 0x0, 0x0, 0x40080012000029091208d89, 0x8000009049480c8192223c1⟩,
  ⟨64, 2112, 16384, 0x2fafff80, 0x2, 0x0, 0x0, 0x1000c21281a574, 0x10812cb123625333b407⟩,
  ⟨66, 2912, 16385, 0x2fafff80, 0x2, 0x0, 0x0, 0x2000040222810c2d, 0x40020300604a541a842212487⟩,
  ⟨128, 384, 16384, 0x387e007e, 0x6000001, 0x0, 0x1000000000000801412208c08, 0x8001000600495180229c27528, 0x92000d0042021674d65b8878⟩,
  ⟨132, 3488, 16385, 0x387e007e, 0x6000001, 0x0, 0x10008222000c10, 0x1016ac24010e1810c27d12, 0x20051c03560096e01227c910⟩,
  ⟨144, 960, 18432, 0x39fe79fe, 0x6018601, 0x0, 0x0, 0x810000001000c22420, 0x1020004000013803430960⟩,
  ⟨148, 4064, 18433, 0x39fe79fe, 0x6018601, 0x0, 0x0, 0x10010880000001000400000, 0x201530001000904002000000⟩,
  ⟨160, 1472, 16512, 0x3ffff7ff, 0x800, 0x0, 0x0, 0x20000000400404032ba1881c2b, 0x4000000441288b314079⟩,
  ⟨192, 2496, 16512, 0x3fffaffe, 0x4000, 0x0, 0x0, 0x2090041809026d29, 0x11800442c45b13a141⟩,
  ⟨256, 640, 16384, 0x38780078, 0x18001, 0x0, 0x80000800008020b6, 0x9842404079040a9c1f38c, 0x80000504348044383808e3e⟩,
  ⟨260, 3744, 16385, 0x38780078, 0x18001, 0x0, 0x400200c, 0x48000040000040a259919248d, 0x4482410311461100b92004a9⟩,
  ⟨264, 960, 18432, 0x38787878, 0x6018601, 0x0, 0x0, 0x10000000822001588105, 0x8104104900011042700⟩,
  ⟨268, 4064, 18433, 0x38787878, 0x6018601, 0x0, 0x0, 0x102000000000002001180000, 0x10c2c1000104100001000000⟩,
  ⟨288, 1728, 16512, 0x3fff97f9, 0x4000, 0x0, 0x0, 0x10018801133802cdbd83, 0x120110083d5413a8063b3⟩,
  ⟨320, 2752, 16512, 0x3fff87f8, 0x800, 0x0, 0x0, 0x200400700b99cb58, 0xc0000011232420421b208192⟩,
  ⟨512, 1152, 16384, 0x7878005, 0x2, 0x0, 0x28000116ee1f, 0x985301006c0000522c74c, 0x80000000001438216⟩,
  ⟨514, 1952, 16385, 0x7878005, 0x2, 0x0, 0x20ed3800, 0x261114000443102ac0021, 0x20404002012200⟩,
  ⟨520, 1472, 16512, 0x3ffff007, 0x800, 0x0, 0x0, 0x220100000c029035a81c4, 0x40210c0900⟩,
  ⟨528, 1728, 16512, 0x3fff9805, 0x4000, 0x0, 0x0, 0x101040000121e04e5, 0x208000030701d0⟩,
  ⟨576, 3264, 18432, 0x7878285, 0x502, 0x0, 0x0, 0x810a1315004013820980605, 0x2000000088000404000012084⟩,
  ⟨578, 4064, 18433, 0x7878285, 0x502, 0x0, 0x0, 0xa8628400000012000000000, 0x2000120000000000000002000⟩,
  ⟨1024, 2176, 16384, 0x7878000, 0x2, 0x0, 0x1233d49100421380394afad, 0x41400200319042ece180e4, 0x24a0b024196010022⟩,
  ⟨1026, 2976, 16385, 0x7878000, 0x2, 0x0, 0x100b1b14100c240d15a8464, 0x240000010010c242890a81e5, 0x2080a68024018000060⟩,
  ⟨1032, 2496, 16512, 0x3fffa002, 0x4000, 0x0, 0xa0400211002017007852a25, 0x100003222466123800a45, 0x4028106212022⟩,
  ⟨1040, 2752, 16512, 0x3fff8000, 0x800, 0x0, 0x229500004702900caad81, 0x10010000a2801505eaef008b, 0x2404100413aa10000⟩,
  ⟨1056, 3264, 18432, 0x7878000, 0x502, 0x0, 0x8078f50006c61015180320, 0x20000300080205000010a81a0, 0x20000010000020⟩,
  ⟨1058, 4064, 18433, 0x7878000, 0x502, 0x0, 0x8001884910100800001180000, 0x22100000800000000010a0000, 0x4000000000004000000000⟩,
  ⟨2048, 1280, 16384, 0x7777, 0x888, 0x0, 0x240000000010000e680ca1c6e5, 0x2020f00425e20e25e, 0x24a02042000402e⟩,
  ⟨2049, 1504, 16385, 0x7777, 0x888, 0x0, 0x8288313d0884072e4, 0x8081ea014006202274, 0x8020a0204000020a4⟩,
  ⟨2064, 1856, 16896, 0x38787fff, 0x0, 0x0, 0x20100820a0e0a5c4, 0x200c24c150ad8a1204e, 0xc04c410420000088⟩,
  ⟨2112, 3392, 16896, 0x786fff7, 0x10000, 0x0, 0x8001801d240, 0x10002081881ca78, 0x448028602000002⟩,
  ⟨2304, 1920, 16896, 0x1878777f, 0x0, 0x0, 0x201041044c8e0e110a0, 0x40204024890a1ca5a, 0x2404080220000aa⟩,
  ⟨2368, 4032, 16904, 0x1ffef7ff, 0x20010800, 0x0, 0x40000000, 0x400002001000c858, 0x2040008200000000⟩,
  ⟨3072, 3456, 16896, 0x287f777, 0x4000000, 0x0, 0x0, 0x801542caa1884e, 0x20048408422000002⟩,
  ⟨3088, 4032, 16904, 0x3a9ff777, 0x4400800, 0x0, 0x0, 0x40000000c0801400c8200008, 0x24040400420000000⟩,
  ⟨4096, 2304, 16384, 0x2e2e, 0x40c0, 0x0, 0x20000000200420090b81406c, 0x4e40c23225a0f6, 0x0⟩,
  ⟨4097, 2528, 16385, 0x2e2e, 0x40c0, 0x0, 0x219d420aa1c15110, 0xc00042004168008310218a1a, 0x0⟩,
  ⟨4112, 2880, 16896, 0x38186eee, 0x0, 0x0, 0x2061a128022606c, 0x400000000804c0206922760ee, 0x0⟩,
  ⟨4128, 3392, 16896, 0x7846eae, 0x10000, 0x0, 0x283010302811132, 0x20002aa00618732472022, 0x0⟩,
  ⟨4352, 2944, 16896, 0x8782e6e, 0x0, 0x0, 0x4000000208010c00ac03036, 0x244a802452244e8d6, 0x0⟩,
  ⟨4384, 4032, 16904, 0xffc2eee, 0x10014000, 0x0, 0x0, 0x8aae00040522442000, 0x0⟩,
  ⟨4608, 3456, 16896, 0x7ae2e, 0x4000000, 0x0, 0x0, 0x40000000000000130682e4, 0x0⟩,
  ⟨4624, 4032, 16904, 0x3807ae2e, 0x4084000, 0x0, 0x0, 0x40000000040000120600e4, 0x0⟩,
  ⟨8192, 1536, 16384, 0x1111, 0x40c0, 0x0, 0x3143300ae060ab450f27e7f7, 0x0, 0x0⟩,
  ⟨8193, 1760, 16385, 0x1111, 0x40c0, 0x0, 0x4cc0854c2fa0bc781, 0x0, 0x0⟩,
  ⟨8200, 1856, 16896, 0x380051d1, 0x0, 0x0, 0x4000020040a2215027412a36, 0x0, 0x0⟩,
  ⟨8256, 3648, 16896, 0x3805191, 0x4000000, 0x0, 0x82cbc953405942a0de, 0x0, 0x0⟩,
  ⟨8320, 1920, 16896, 0x701151, 0x0, 0x0, 0x4400000068aee8695d4008d58, 0x0, 0x0⟩,
  ⟨8384, 4032, 16904, 0x3f011d1, 0x4084000, 0x0, 0x40002028ac8820050008048, 0x0, 0x0⟩,
  ⟨9216, 3712, 16896, 0x29111, 0x10000, 0x0, 0x101127dce81507079327652a6f, 0x0, 0x0⟩,
  ⟨9224, 4032, 16904, 0x20029111, 0x10014000, 0x0, 0x8a0540a81002051027052a25, 0x0, 0x0⟩,
  ⟨12288, 3840, 18432, 0x3333, 0x4ccc, 0x0, 0x22009400080205841234b0100, 0x0, 0x0⟩,
  ⟨12289, 4064, 18433, 0x3333, 0x4ccc, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16384, 2560, 16384, 0x0, 0x888, 0x102800010307ff, 0x0, 0x0, 0x0⟩,
  ⟨16385, 2784, 16385, 0x0, 0x888, 0x2001effffd35, 0x0, 0x0, 0x0⟩,
  ⟨16392, 2880, 16896, 0x20000888, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16416, 3648, 16896, 0x1000880, 0x4000000, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16512, 2944, 16896, 0x200008, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16544, 4032, 16904, 0x1200088, 0x4400800, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16896, 3712, 16896, 0x0, 0x10000, 0x164000200f7ffffffffe3fffe, 0x0, 0x0, 0x0⟩,
  ⟨16904, 4032, 16904, 0x0, 0x20010800, 0x344400028feedbfe8ff820cdf8, 0x0, 0x0, 0x0⟩,
  ⟨18432, 3840, 18432, 0x0, 0x4ccc, 0x8000407d5126fe7977dfaff5, 0x0, 0x0, 0x0⟩,
  ⟨18433, 4064, 18433, 0x0, 0x4ccc, 0x8abbfffdf991269171075e2034, 0x0, 0x0, 0x0⟩
]
    pcs := pack7
    num := 104
    attNum := 104 }

set_option maxHeartbeats 1000000 in
private theorem shape7 : shapeOK 7 data7 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered7 : isSorted data7.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_7 : seedValid 7 data7 0 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed64_7 : seedValid 7 data7 64 40 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds7 : ∀ j < data7.num,
    coneOK 7 (data7.pcs.get j) = true ∧ checkedBans (data7.pcs.get j) = true ∧
      (j < data7.attNum → attendAll (data7.pcs.get j) = true) :=
  @seed_sound 7 data7 (@seed_join 7 data7 0 64 40 seed0_7 seed64_7)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_7 : allRange (rowValid data7) data7.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_7 : allRange (rowValid data7) data7.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_7 : allRange (rowValid data7) data7.rs 32 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v48_7 : allRange (rowValid data7) data7.rs 48 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v64_7 : allRange (rowValid data7) data7.rs 64 8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_7 : allRange (step1 data7) data7.rs 0 69 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s69_7 : allRange (step1 data7) data7.rs 69 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s71_7 : allRange (step1 data7) data7.rs 71 1 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows7 : ∀ r ∈ data7.rs, rowValid data7 r = true :=
  allRange_sound (rowValid data7) data7.rs 72 (by decide) (allRange_join (rowValid data7) data7.rs 0 32 40 (allRange_join (rowValid data7) data7.rs 0 16 16 v0_7 v16_7) (allRange_join (rowValid data7) data7.rs 32 16 24 v32_7 (allRange_join (rowValid data7) data7.rs 48 16 8 v48_7 v64_7)))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps7 : ∀ r ∈ data7.rs, step1 data7 r = true :=
  allRange_sound (step1 data7) data7.rs 72 (by decide) (allRange_join (step1 data7) data7.rs 0 69 3 s0_7 (allRange_join (step1 data7) data7.rs 69 2 1 s69_7 s71_7))

private def pack8 : Packs :=
(.branch 101
(.branch 50
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x543201002, 0x1e26a9d71d2f, 0xdc3e8a, 0x9d090707⟩, ⟨0x1a8001005, 0xccf77736ea9, 0x35562, 0x15092517⟩, ⟨0x258008410, 0xe1aaf7af5f1, 0x18528a, 0x130d0707⟩, ⟨0x3a0100201, 0xd1995f7fb99, 0x1f505e, 0x110b0d43⟩, ⟨0x131082004, 0x1cdcb7b734e1, 0x3de63, 0x910b150b⟩, ⟨0x252100402, 0xe5a8ee7f58d, 0x1c659a, 0x15490d07⟩])
(.leaf [⟨0x515808420, 0x8e7eb3543ee, 0x6e1e464, 0x5d0b1513⟩, ⟨0x1aa200220, 0x9ec6f5e4e6e, 0x1ed45b, 0x37090d0b⟩, ⟨0x4c4609010, 0x19a5797e9a72, 0xb9ef27, 0xd9191583⟩, ⟨0x190f88090, 0xab731fd1e75, 0x1e859eb24, 0x5d791513⟩, ⟨0x4700a0010, 0x1f1aabd2b8b9, 0x3eb8a, 0x114b0507⟩, ⟨0x198411000, 0xb470dfddf4e, 0x1f0296, 0x170d4503⟩]))
(.branch 6
(.leaf [⟨0xe6944000, 0x9ffa9561c6b, 0x61def17, 0xd99d0503⟩, ⟨0x434040600, 0xac98bfc9f72, 0x3569d, 0x190d2d03⟩, ⟨0x2aa800001, 0xd59f17b9875, 0x1e8ad7, 0x3d090583⟩, ⟨0x170100420, 0x1dad0d462d4f, 0x1f0b7b, 0x1129850b⟩, ⟨0x690800900, 0x1317ea2b9fac, 0x147cdd, 0x19092d03⟩, ⟨0x310422004, 0x8dbcada4ddd, 0x3725b, 0x130b0d0b⟩])
(.leaf [⟨0x292d00000, 0x14bdf26a347d, 0x1eea74, 0x73190503⟩, ⟨0x298c40000, 0x1838af66d5ce, 0x2fe56, 0x97490503⟩, ⟨0x166222004, 0x9ea7cdeea7a, 0xb9a2a3, 0x1f0d150b⟩, ⟨0x623800080, 0xf5439b1547e, 0x1f5791, 0x5d090703⟩, ⟨0xb6012000, 0x137a55e8fad6, 0x1a8ce3, 0x59190d03⟩, ⟨0x7d000010, 0x1e668ddbd74c, 0x1c62ba, 0x97090507⟩, ⟨0x1500a2100, 0x1b96ab361eae, 0x1b89a7, 0x11599503⟩])))
(.branch 12
(.branch 6
(.leaf [⟨0x231042004, 0x11da779ca6b5, 0x37eb2, 0x910d4507⟩, ⟨0x27b000000, 0x12a7ceb89be2, 0x185ebe, 0xd5090503⟩, ⟨0x1b0110020, 0xd7b8dfc9ba3, 0x185f12, 0x111d0507⟩, ⟨0x492c80000, 0x14c8be3d3cfd, 0x1a8af1, 0x790b0503⟩, ⟨0x29a010100, 0x1e6655ebd74e, 0x37ca1, 0x55190703⟩, ⟨0x4d0080110, 0x16358f7d1fac, 0x3dd2e, 0x11192543⟩])
(.leaf [⟨0x621b24800, 0xf29e9d79c6a, 0x7c9f5e3, 0x9d9d0d03⟩, ⟨0x6a0004804, 0x13266b9edc7a, 0x3dc4e, 0x110b0743⟩, ⟨0x4a5210800, 0x15a599fe1e75, 0x176695, 0x5d0d2503⟩, ⟨0x430051008, 0x11635fce65e9, 0x1e82aa, 0x110f2507⟩, ⟨0x4c0809801, 0x19c94f46abce, 0xf438f7, 0x19194d83⟩, ⟨0x4b0010030, 0x10f5aafed2f4, 0x2ee73, 0x110b054b⟩]))
(.branch 6
(.leaf [⟨0x4b6800000, 0x15fc56feac63, 0x2eecd, 0x3b090503⟩, ⟨0x19c238004, 0x1a1bea6ea9f1, 0x38a57394, 0x974f0513⟩, ⟨0x701c00082, 0x15387e4ff58d, 0xc2d672, 0x3b094507⟩, ⟨0x381a08040, 0x1ca68dd9dd67, 0x1ba64c, 0x1f0b0513⟩, ⟨0x2b0040044, 0xd5e7ebbdc8b, 0x35f22, 0x11190517⟩, ⟨0x31050000c, 0xbbae65a9a67, 0x1c6535, 0x15190563⟩])
(.leaf [⟨0x4a6804000, 0x15e88fdceed5, 0x2e559, 0x3d0b0503⟩, ⟨0xba801008, 0xa5bb94f1c7d, 0xdc74e3, 0x9d09150b⟩, ⟨0x5100a0006, 0x18ab1f5eba66, 0x37fab, 0x11c9052b⟩, ⟨0x13d000104, 0x1a3e7d8bd54e, 0xc3b38a, 0x5b090707⟩, ⟨0xe8a41002, 0x9fc6e554c6f, 0x71bb25b, 0x9b0b0d0b⟩, ⟨0x613480004, 0x13ed51ea166e, 0x17b57b, 0x3d89050b⟩, ⟨0x4c6204002, 0x13aa9e26eba7, 0x1ef653, 0x9b0d050b⟩]))))
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x580411001, 0x1e6551d91a5f, 0x2f71a, 0x19190d07⟩, ⟨0xb0080844, 0x166e7bdbb855, 0x146554, 0x110d2517⟩, ⟨0x270000c40, 0xe53ce48d5bb, 0x1c5cee, 0x11092d43⟩, ⟨0x51401000a, 0x18c77adf2779, 0x2e513, 0x1519050f⟩, ⟨0x510480208, 0x113ecdc75d4f, 0x1b85e2, 0x15891507⟩, ⟨0x580101282, 0xec831fbae75, 0xe29aca, 0x110b2f07⟩])
(.leaf [⟨0x560080401, 0x8bf743bc32a, 0x37b5e, 0x11290d43⟩, ⟨0x54000100b, 0x1ec98b472d4f, 0x3d795, 0x11090d67⟩, ⟨0x622a20808, 0x11ea57c8e3d5, 0x7babf23, 0xb919150b⟩, ⟨0x450021802, 0x13e2a9f5b2ae, 0x187de7, 0x11499583⟩, ⟨0x700024202, 0x1ab8676d754e, 0x3ed6f, 0x11692583⟩, ⟨0x4a1bc0410, 0xeaf37599e75, 0x2f652a64, 0x1f2f1513⟩]))
(.branch 6
(.leaf [⟨0x632020004, 0x6aebcd3694b, 0x37bd5, 0x910d0523⟩, ⟨0x3c0002180, 0x159516fbf8e9, 0x1c6a6e, 0x11096703⟩, ⟨0x1b0001044, 0x1949cd749abe, 0x1af1da, 0x1109850f⟩, ⟨0x2a2d0c000, 0x10eeaf2ede9e, 0xbd33a1, 0x1f5b0503⟩, ⟨0x621a40004, 0x1332acd7fca9, 0x1f768f, 0x9d0b0583⟩, ⟨0x584004202, 0x11edcd6b9756, 0x147f63, 0x9129150b⟩])
(.leaf [⟨0x2d8048000, 0x1ecd0a672d4f, 0x3eafc, 0x19990503⟩, ⟨0xb0980800, 0x15e5b9be967c, 0x185514, 0x151d1503⟩, ⟨0x692c00000, 0x14e5989d323d, 0x3dd7e, 0xf1090503⟩, ⟨0x610848008, 0x1357d1b79e56, 0x35716, 0x191d0543⟩, ⟨0x2e0044040, 0xf2e6f562e5e, 0x1a8e64, 0x111b0513⟩, ⟨0x1e4006000, 0x1633e678acbd, 0x170fcb, 0x910b0d03⟩, ⟨0x700024300, 0xbc7ab3517af, 0x3efa1, 0x11c91703⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0xf0101800, 0x1ded516a9a7c, 0x17711c, 0x11191d03⟩, ⟨0x1a0005240, 0x8bbbc7f3c7d, 0x17050c, 0x110d1713⟩, ⟨0x2b0140200, 0xee3e1c26e9d, 0x17e0bb, 0x118d0d03⟩, ⟨0x2a2a00040, 0xcff8d4b5d63, 0x377cc, 0x9b090513⟩, ⟨0x331000240, 0x13abb94622f5, 0x146fdb, 0x91090d0b⟩, ⟨0xe625a480, 0x15ceb78764cd, 0xa3f4e9537, 0x9d2fd503⟩])
(.leaf [⟨0x462001088, 0x177299ee7ca8, 0x2e71e, 0x19091d43⟩, ⟨0x471041000, 0x1bd34a68b5f4, 0x35f63, 0x31190d03⟩, ⟨0x5a4004004, 0x1ec2caab6a1f, 0x3eb96, 0x510d0543⟩, ⟨0x692c00000, 0xe2c6e5ed87b, 0x3dc7e, 0xd3090503⟩, ⟨0x467000080, 0xf55d1b15c7b, 0x35ef4, 0xd9091503⟩, ⟨0x620ee0000, 0x117e758cd372, 0x61deea1, 0xd91f0503⟩, ⟨0x390500004, 0x18baaf3eb316, 0x1c6aa4, 0x15190513⟩]))
(.branch 6
(.leaf [⟨0x561080080, 0x14f4f4f16645, 0x1e8d67, 0x31198503⟩, ⟨0x15710c001, 0x1daa745aaa77, 0x3d0cf88b, 0x9b1f050b⟩, ⟨0x5a4000280, 0x8bbf273ee65, 0x2fd4b, 0x31090f03⟩, ⟨0x6a0000a01, 0x1f36a5d61c57, 0x2fdcc, 0x11098713⟩, ⟨0x545200100, 0xf5b0beb9f95, 0x1c6473, 0x57090d03⟩, ⟨0x1bc000004, 0x1daa6e92e8cf, 0x1f0ab3, 0x5509050b⟩])
(.leaf [⟨0x232b24208, 0x1734577d3e6e, 0x1a8354c67, 0x375b1583⟩, ⟨0x4d4000900, 0x1bca9eee9a9c, 0x35fce, 0x91094703⟩, ⟨0x2b0800840, 0x1cea9defeb11, 0x35fa4, 0x51091513⟩, ⟨0x51440000c, 0x1ac2bbdcb57c, 0x35395, 0x53090527⟩, ⟨0xd700a000, 0x8b7af5ed873, 0xa3e5f4, 0xd5491503⟩, ⟨0x520025200, 0x116e6f74beae, 0x187c8c, 0x114d1703⟩, ⟨0x1c4602000, 0xd6d4f5e1f5e, 0x17846c, 0x37091503⟩])))))
(.branch 51
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x580490001, 0xbed4b509f66, 0x2f53d, 0x15990523⟩, ⟨0xed054001, 0x1579ce65e98d, 0x28ed7aba, 0x9dad0507⟩, ⟨0x540e21000, 0xca43597fa72, 0xc3bc6f, 0x5b298503⟩, ⟨0x340120101, 0xfdb8a8b15dd, 0x1879a6, 0x11591543⟩, ⟨0xe6300000, 0x19c28fd575eb, 0x2ea74, 0x73190503⟩, ⟨0x350000148, 0xf23f454a3eb, 0x3dd26, 0x11091553⟩])
(.leaf [⟨0xf8001800, 0x13dc72ee2e5d, 0x147d59, 0x31090f03⟩, ⟨0x1a0fa1000, 0x1677918b7c55, 0x2efd932b, 0x9b3b0d03⟩, ⟨0x540221100, 0x1f432a75a3af, 0x3eddc, 0x51891d03⟩, ⟨0x4c4604800, 0x1f22abd2dcf9, 0x179cd4, 0x5b0d1503⟩, ⟨0x660040401, 0x11d54ee7f78a, 0x1b8aae, 0x110d2543⟩, ⟨0x535000200, 0x10aaae8efdd9, 0x1b8a77, 0x53098503⟩]))
(.branch 6
(.leaf [⟨0x692808000, 0x1bc8567527cc, 0x2eeee, 0x39490503⟩, ⟨0x663000001, 0x14bc32f3bea9, 0x1c5d9e, 0x59090543⟩, ⟨0x631040004, 0x14e7baaac33b, 0x1c6ba4, 0x51190513⟩, ⟨0x2d0100900, 0xd798cfcdd5a, 0x35e6e, 0x110b6503⟩, ⟨0x437800000, 0xace7ebbc21a, 0x2ea8b, 0x3f090503⟩, ⟨0x780800101, 0x11323cbeea83, 0x146e72, 0x13094507⟩])
(.leaf [⟨0x2d2100100, 0x1de58a645567, 0x3dd66, 0x31194503⟩, ⟨0x2d2002100, 0x13a65e59a367, 0x1bd169, 0x31092703⟩, ⟨0x660004c00, 0xc6eafc5432b, 0x1b8b8b, 0x11490f03⟩, ⟨0x554008400, 0x18facaeac51e, 0x1f0b4e, 0x310b4503⟩, ⟨0x681610800, 0x11aa7ddbfaca, 0x1baba4, 0x75191503⟩, ⟨0x4a2c80080, 0xb77e9d59c6a, 0x1f27e7, 0x9d198503⟩, ⟨0x198694000, 0x17a60e589dec, 0xdd572a, 0x3d3d0503⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x314c72c01, 0xefe72824547, 0xd4bc75cce, 0x5b6b4f43⟩, ⟨0x1c4a02002, 0x19c3795d237e, 0xb82763, 0x3d09150b⟩, ⟨0x436800008, 0x8def7b562c4, 0x35f8e, 0xd3090543⟩, ⟨0x470001018, 0xefd31a72a9f, 0x1c5c57, 0x11090787⟩, ⟨0x63004000c, 0x171ebbae9716, 0x37bf4, 0x11890553⟩, ⟨0x74000008a, 0x1593e2dbaca9, 0x3ebfb, 0x1109858b⟩])
(.leaf [⟨0x349400081, 0x15af315baf35, 0x179a8b, 0x3709070b⟩, ⟨0x135900000, 0x14bf8f4f2e2c, 0x2ec6c, 0x73190503⟩, ⟨0x2d8040002, 0xe6a8f9afa98, 0x3dc4f, 0x130b0583⟩, ⟨0x586434004, 0x1193ecdaddd1, 0x6afa8bb, 0x9d9d050b⟩, ⟨0x662004008, 0xab9ccacebba, 0x3eb8b, 0x510b050b⟩, ⟨0x584400005, 0xa7ef1b76b17, 0x2e663, 0x1b09051b⟩, ⟨0x15d000002, 0x18cf7acfca99, 0x14646d, 0x37090523⟩]))
(.branch 6
(.leaf [⟨0x4c0001013, 0xf195726a9de, 0x1e8b15, 0x11092537⟩, ⟨0x6a0040201, 0xecebeb89c1c, 0x2ee8d, 0x110d0723⟩, ⟨0x492080202, 0x197f4e65ba8f, 0x2eb25, 0x31191523⟩, ⟨0x290002310, 0xcfe8dd76427, 0x1a88ca, 0x11091f07⟩, ⟨0x530080208, 0x1abefc47ab0e, 0x35e6d, 0x110b2523⟩, ⟨0x320002288, 0x17985e49e5af, 0x1c5767, 0x11093d83⟩])
(.leaf [⟨0x25004200a, 0x18c52bd775e9, 0x3eeda, 0x11890d0f⟩, ⟨0x342724000, 0x19f4557e5346, 0xdd1737, 0x1fd90503⟩, ⟨0x319800102, 0xe1a72fbf8b5, 0xf422dc, 0x1f090d13⟩, ⟨0x652020100, 0xa7a66feea5a, 0x35e96, 0x150d4503⟩, ⟨0x154002402, 0xcc8873575ee, 0x1a8b9c, 0x31094d13⟩, ⟨0x2a0002015, 0xb3af9dd1c7d, 0x146963, 0x1109153b⟩, ⟨0x360002480, 0xc588fbe5993, 0x1f0b9f, 0x1109cd03⟩]))))
(.branch 25
(.branch 12
(.branch 6
(.leaf [⟨0x525000005, 0x1d4951d99c6f, 0x35bda, 0xb109050f⟩, ⟨0x261002011, 0x1ce8abd7e46c, 0x3eed3, 0x91090d0f⟩, ⟨0x380002007, 0xac3f15947f5, 0x17871f, 0x11090d9b⟩, ⟨0x290002114, 0x19dbd1cb9ed5, 0x3e863, 0x1109171b⟩, ⟨0x25b000002, 0x113617967c0b, 0x170d7e, 0xf1090543⟩, ⟨0x1a9880001, 0x1f4b2a2ea2be, 0x1b97f5, 0x9b490523⟩])
(.leaf [⟨0x2d0002012, 0x1a5a3bdf34cc, 0x3dc7d, 0x110907a3⟩, ⟨0x711a00002, 0x8cbee6ee7d1, 0x1bdcbe, 0xd5090543⟩, ⟨0xd4100012, 0xef874ff285d, 0x146b94, 0x31490517⟩, ⟨0x62004000d, 0xce8afd565e9, 0x1c68a7, 0x11190597⟩, ⟨0x164120001, 0x8dcfabf5c7c, 0x35713, 0x191d050b⟩, ⟨0x660004410, 0xe13908b5e19, 0x35fad, 0x11492523⟩]))
(.branch 6
(.leaf [⟨0x2c0002111, 0xb99a3a6d7f2, 0x1477a7, 0x11094d93⟩, ⟨0x511001104, 0x162c1eaa9c5f, 0x1c5ff2, 0x9109c507⟩, ⟨0xe8141001, 0x14ac9cbe8e19, 0xe339b6, 0x19594543⟩, ⟨0x494008014, 0x9ede986d3d6, 0x2f6bb, 0x190d058b⟩, ⟨0x388000086, 0xd7ba5731aa7, 0x187f95, 0x91094527⟩, ⟨0xe8005800, 0x1c4d2af59c68, 0x375de, 0x15894d03⟩])
(.leaf [⟨0x4900c0104, 0x1dda8ef398d5, 0x187c4b, 0x114b070b⟩, ⟨0x382790008, 0x8cf85773a57, 0x37ad69ce, 0x5d9b0543⟩, ⟨0x269240000, 0x10fb95fd2a73, 0x1856bc, 0x9d190503⟩, ⟨0x1e4104000, 0x10e69dd5fbd1, 0x2fc74, 0x13590503⟩, ⟨0x4b2080200, 0x1027bd289bbb, 0x147ccc, 0x190b1503⟩, ⟨0x451049000, 0x1a12d5df5779, 0x3e6a7, 0x191d8503⟩, ⟨0x2b0140004, 0x13234b4abafe, 0x1af1e7, 0x11990583⟩])))
(.branch 13
(.branch 6
(.leaf [⟨0x338020004, 0x179994252f9d, 0x2fcef, 0x19290583⟩, ⟨0x154b4b400, 0x18370d5caa3b, 0xdc7c4ab66, 0xd32f7503⟩, ⟨0x5a4000084, 0x1f528bd4ccd7, 0x3dcad, 0x15092523⟩, ⟨0x1e0101001, 0x1bda198f1e5a, 0x35f25, 0x11191523⟩, ⟨0x430001610, 0xa7b9def7a54, 0x2eccb, 0x11094f0b⟩, ⟨0x690008014, 0x173ea7aecc11, 0x3eba6, 0x11490553⟩])
(.leaf [⟨0x3a8800080, 0xfcd2eeade53, 0x185e56, 0x17094503⟩, ⟨0x6c0040101, 0xe99d3c52d7c, 0x1b8bbd, 0x11498523⟩, ⟨0x551088000, 0x1662bb9902fd, 0x1e8d61, 0x311b0503⟩, ⟨0x1c4006002, 0xac98bff1cd5, 0x1e8bdc, 0x31890d13⟩, ⟨0x5c0401001, 0x1e89ac6d23b8, 0x35f5d, 0x31090d23⟩, ⟨0x544a2c000, 0x1d9b327a9ab7, 0xf595cc, 0x1f9b0503⟩, ⟨0x5c0088001, 0x16239f9da9a9, 0x37bd6, 0x118d0543⟩]))
(.branch 6
(.leaf [⟨0x780c04000, 0x15c8beb91c7b, 0x1c5c6d, 0x33290503⟩, ⟨0x4d2c01000, 0x10def2b7ae74, 0xc3d673, 0x5b090d03⟩, ⟨0x380f28001, 0x18a55f2e73ee, 0x2e08b9aa, 0x1f790507⟩, ⟨0x4c0045002, 0x13945675e7af, 0x3d8aa, 0x111d2507⟩, ⟨0x269200010, 0x101bd63aabdc, 0x1a82b7, 0x57090583⟩, ⟨0x700820003, 0x14467e48e3bd, 0x1c577a, 0x19290587⟩])
(.leaf [⟨0x780000203, 0x12b38f4e05f5, 0x1f0af3, 0x11090d4b⟩, ⟨0x238040600, 0x14e9d3caeed1, 0x3572c, 0x19193503⟩, ⟨0x545600000, 0x15c899ba9dc4, 0x1f0395, 0x77090503⟩, ⟨0x450001c02, 0x132afd5da3bc, 0x35b0d, 0x11093723⟩, ⟨0x680000096, 0x1ca8ef57666c, 0x37ef2, 0x1109854f⟩, ⟨0x29b008200, 0x1c4a8ee7e59d, 0xa3ba53, 0x3b0d0d03⟩, ⟨0x692000006, 0xc5df173287d, 0x178ce2, 0x19090517⟩]))))))


private def data8 : Data :=
  { triplePts := 2016
    actions := [(0xba7698543210, 0xea96dc85b743201), (0xb9a875643210, 0xdecba8974365120), (0xb975a8643210, 0xda84ec93b765102), (0xb7a695843210, 0xae96d8c543b7021), (0xb795a6843210, 0xad84e9c365b7012)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x1f, 0x0, 0x400000000000040000000000100000000000000000000, 0x1100408000004008060001040424100022000004080001200, 0x24590041800b00c04b1f82052d4527140462403d9e294bc53c1⟩,
  ⟨1, 224, 4, 0x1d, 0x2, 0x0, 0x2000000000001200, 0x100000000001d18214a441c1, 0x800006010c87bd78d0b41ffbfd370f0b0aafba⟩,
  ⟨2, 800, 4, 0xa, 0x10, 0x0, 0x40800013c1, 0x5000000001b08196bcfdf3, 0x820000060218041813aa0f1c955ff8821df377f46f⟩,
  ⟨4, 1344, 4, 0x0, 0x1, 0x0, 0x20000040800413f1, 0x4084008024429538eecbe7fcf, 0x802843000502068802dd39daf7779feba3ff7c⟩,
  ⟨8, 1056, 128, 0x1e, 0x1, 0x0, 0x20000002a212a0c8, 0x808014c420008066480a342895ebf28, 0x40001100000000f0018012b151c6c0f62446ddaaa6d70bd7⟩,
  ⟨16, 2080, 2048, 0x1e, 0x1, 0x0, 0x80000000020008000e00029aa, 0x100000000000200011e4010100964165831ee95a3b44, 0x210008022000400026c397c06a44475daaa6fd7b31⟩,
  ⟨20, 3424, 2049, 0x1e, 0x1, 0x0, 0x200010004000000040008000081e00a8, 0x800004108000889590320016443002ac4c3b20cb, 0x400002044060a10280008420d2e84269519da98229d4921a428⟩,
  ⟨32, 576, 128, 0x5, 0x10, 0x0, 0x980400000800208000800012a99f, 0x4200000a0080042a843811c2a54ef244778528638, 0xc520000051204c3205a57542720422d8c836596917⟩,
  ⟨40, 1632, 160, 0x1d, 0x2, 0x0, 0x2021024084807c8a, 0x4000480014014c2e35c4ae6ba, 0x800200040001820208a1a9000406630934ca916e40281e⟩,
  ⟨48, 2656, 2080, 0x1f, 0x0, 0x0, 0x100000000000001000280005d10, 0x21030000c3000e3d62e60f1c345, 0x8000000000041270881c41ef016de7e0862514d15⟩,
  ⟨64, 2112, 2048, 0x5, 0x10, 0x0, 0x1400100202144908d8020abef, 0x400000000000081040420401386d6f8a13fb5a3e10, 0x1010801b105e11090820dc22c2420c96a90d572f1⟩,
  ⟨66, 2912, 2049, 0x5, 0x10, 0x0, 0x40000000400237a00ca02f80, 0x800000040008001c0114b1266a52d92, 0x84c0100014091184e06180111080c89819118025440072008⟩,
  ⟨72, 3168, 2080, 0x1d, 0x0, 0x0, 0x800000002000000200004098e10d143, 0x800080000420000005026ce84299d79d133, 0x12000080440006011801c0288885cbc37e4a43d89d18055⟩,
  ⟨128, 384, 128, 0x0, 0x2, 0x0, 0x400010000000000180004007e1730b13, 0x48200000001000002401090524018aaf0d8b00a238, 0x20000000002000084080044aa000c440589c0b4fe3a67⟩,
  ⟨136, 1440, 160, 0xa, 0x10, 0x0, 0x2000102617a91450a, 0x800042000010000c1c04c0efe29097180b8, 0x100000002000040080001e248a3c69d5801e⟩,
  ⟨144, 2464, 2080, 0x1a, 0x0, 0x0, 0x200000000388a6f12, 0x4000000010808008401f4d5b3ac822a81, 0x100808101008000c90002918cd21b0ec883e17⟩,
  ⟨160, 960, 160, 0x0, 0x1, 0x0, 0x10000000000000000351881f6d16, 0x2010020002000808400070c52bf0ef3a290, 0x10000000000000008012010f142a985c592c16⟩,
  ⟨168, 2016, 168, 0x0, 0x1f, 0x0, 0x40400000000000000000200010a710ac04402, 0x8000001c210420001600328040000c422108408090, 0xa00002230000001000021000080004060108040a1048400016⟩,
  ⟨176, 3040, 2088, 0x1e, 0x1, 0x0, 0x1000000000000000000000000004000000000010280804d14, 0x8000000000000c0904210a10a90040800116542200800200, 0x8000023010871080a0010000005804a80101c200040000c14⟩,
  ⟨192, 2496, 2080, 0x5, 0x0, 0x0, 0x4040000000000205d138416f, 0x40000000000000000000000806445e0ce09a77180a9, 0x100000600002c000010084900d0fe08a0cd155906d⟩,
  ⟨200, 3552, 2088, 0x5, 0x10, 0x0, 0x40000000000000040004010320020000102104002, 0x4000000060088005000080602001001400e00840901718020, 0x100004000124c00c0200188a409000019200e20a00c01518004⟩,
  ⟨256, 640, 4096, 0x1e, 0x1, 0x0, 0x8008000109c002208000914d00c63408b76, 0x404280201481001080234c00c11bb27d430d08d816131c, 0x408018802304006054280070c0acc21a2045d9a0a0e65987⟩,
  ⟨260, 1984, 4097, 0x1e, 0x1, 0x0, 0x80000000005000000b2239004006008ac205c0000d8, 0x400000230180100252a3d104158c161217482006004c17008b, 0x2005100e9220020000092a8c06a7119a08261149030408⟩,
  ⟨264, 1696, 4224, 0x1e, 0x1, 0x0, 0x10000405091009a600df40, 0x200000042005402048c8218141156518a843b5b11, 0x6000000000200000000022088ca68b812d4759da1838905⟩,
  ⟨272, 2720, 6144, 0x1e, 0x1, 0x0, 0x1000000004000000024008a01554800ba, 0x2200000080314b6004018813a30744108ebc4c7b008a, 0x80040002827824010200008c22a40b02902ebd4965802a⟩,
  ⟨276, 4064, 6145, 0x1e, 0x1, 0x0, 0x800000028108000000419000000000a8004c000088, 0x18400a2110104800010a140051184120007400002204c13008a, 0x802120049402802000000201288406a5018a00221149010008⟩,
  ⟨320, 2752, 4160, 0x1f, 0x0, 0x0, 0x102c89088776, 0x40000000280802500408042010b00837c13a98fa5b17, 0x10000000140202012000802800048b83adcc13f89c2d825⟩,
  ⟨328, 3808, 4288, 0x1f, 0x0, 0x0, 0x20000240004100980009140, 0x200020810080010540640042050940546000880385111, 0x70800000652000010002802800048b812c4001d81808005⟩,
  ⟨512, 1152, 4096, 0x5, 0x10, 0x0, 0x1000000000010104005980002202998408bc132a274, 0x1020600161080000ac348408d2f3e7c8082498b1cb56c, 0x108019011aa186221b10056240448c016785077⟩,
  ⟨514, 1952, 4097, 0x5, 0x10, 0x0, 0x400000010000021b107340414c342511203c30c0c2500, 0x548001051004028000606007c94ca09501142b1640c2516, 0x400196060c124800200d0909811802144000240e⟩,
  ⟨528, 3232, 4160, 0x1d, 0x0, 0x0, 0x20802010000002469024f0081365fb4, 0x1000110100200000a000848af1493f5d208a1f1d9ed, 0xc004860041000a80200a410a0069c4a0c0371d43d⟩,
  ⟨544, 1728, 4224, 0x5, 0x10, 0x0, 0x900000100000008400911469e2250e8096d9a1, 0x6040208000040080a04089c3cd7e1902872f1c1e9, 0x220004278140248140183001ce08780200852514029⟩,
  ⟨560, 3808, 4288, 0x1d, 0x0, 0x0, 0x400000000000800040040c0001004010202142050680145900, 0x8400001000e50000802000a0000008c3017e1900820f1c141, 0x2003180284942000400402408820014b00680000802514001⟩,
  ⟨576, 3264, 6144, 0x5, 0x10, 0x0, 0x210000002010024240020f914caa2e96, 0x810020000054a0c209001c42314ead2c9e, 0x220200008101108205290800008d0089801c6a704801201c⟩,
  ⟨578, 4064, 6145, 0x5, 0x10, 0x0, 0x202130000000000200500203c20c002400, 0x118002080800000068a4c2010010423044042412, 0x100501208100011b0604100100000c00018018025040002008⟩,
  ⟨1024, 2176, 16384, 0x1d, 0x2, 0x0, 0x8000800200001000100400050004241c208514900ac001a940, 0x220102360220162144100ab028000402ae3c092b4c531a3550, 0x80000800230000104830222810ac0000404100032466150⟩,
  ⟨1026, 2976, 16386, 0x1f, 0x0, 0x0, 0x4000010000000088c108900, 0x826a0080082002020130010080416484c8600012857d98df1, 0x4100080001590080023480060800015243044c⟩,
  ⟨1028, 3520, 16386, 0x1d, 0x0, 0x0, 0x2000000000004000100002448a88515141a8005d900, 0x10022100229290e1312020308245aa10615738e208d7903, 0x400000008600808081102002100f8810216121022016114⟩,
  ⟨1032, 3232, 16512, 0x1f, 0x0, 0x0, 0x801000000030cc52a808, 0x10000000000200880828002000863405d56ac8b, 0x8400000004000080480010080028001001000116246204a⟩,
  ⟨1056, 2752, 16512, 0x1d, 0x0, 0x0, 0x100050005008162808, 0x10000000000008000300000004100862146c9a24fb, 0x400000100000a0000001001400116800241e⟩,
  ⟨1064, 3808, 16544, 0x1d, 0x2, 0x0, 0x0, 0x40002000842e04c00248a, 0x10000000000000000001000000116800200a⟩,
  ⟨2048, 2304, 2048, 0x0, 0x2, 0x400000000000000020010040021247ff, 0x10000000090581a5b406d099c06bc091ed8d08da1002a8b, 0x200010086080002b0c0440200684349001a310faa505a482514, 0x800000000001081010020300800480005002024d20120⟩,
  ⟨2049, 2528, 2049, 0x0, 0x2, 0x1000220000810cdfdfa41, 0x402000000000082281400e0ba29c46917a22efe039cc565b, 0x40000114023900204300002a3882041838ecc901064c006, 0x800408000000200000400200004008014000100008002⟩,
  ⟨2056, 3360, 2080, 0x2, 0x0, 0x0, 0x900000030043083028d2da8d47c11b4996023ec9, 0x884a4004000005000220a8c04107944ac0500e25b8, 0x1002000880a0110820080014001006020104⟩,
  ⟨2080, 2880, 2080, 0x0, 0x0, 0x10000001000200000021b10713eb, 0x1000000000010006224000000450c00d98d6ca118adaecef0ab, 0x8224808080008081009a00b868190b01a4ae1aa, 0x8000c00000020100004000000001026400122⟩,
  ⟨2088, 3936, 2088, 0x0, 0x2, 0x1000080000002910a0288, 0x2000480011082384200040200818a00d4001080186023088, 0x10488200804248508942004810001a800180000080100a20a8, 0x1000400000100c000881a0000000000000001106000000⟩,
  ⟨2304, 2944, 4160, 0x1a, 0x0, 0x0, 0x1000000000000020080820955517f0cb688debc, 0x40404200000400a0c4c01105054a80523e419c, 0x200080020100800000015200000028124⟩,
  ⟨2312, 4000, 4288, 0x1a, 0x0, 0x0, 0x1010400900000801062002020c0488c0549110886001e00, 0x400001000000969e60200640a0020a0580095145080000a0110, 0x100000000000201088020100800080014000000020104⟩,
  ⟨2560, 3456, 4160, 0x5, 0x0, 0x0, 0x402c8c50920409a0ac0d8d9afae3, 0x20000005200000a0244080101f01b2f8190b05a78e1aa, 0x80200800000000800020810004480000203006108022⟩,
  ⟨2592, 4032, 4288, 0x5, 0x0, 0x0, 0x82000004001010440910428a0100c808290a1, 0x4c4001004a4a4808000000981000d808068190201240c1a8, 0x108020480a000000002000000004000000000002400020⟩,
  ⟨4096, 1536, 4096, 0x0, 0x2, 0x80000000000400000404208018d5ffff78d02124030, 0x20005800110463bd0004650001cd822300810c04080637322f8, 0x401004d001000000c0221a0000125880404291120528164, 0x0⟩,
  ⟨4097, 1760, 4097, 0x0, 0x2, 0x4000054ff71559a4aba58fcba00, 0x4203001464f8c21000800404088509516644eb459ed1212, 0x110041400a0814158100002100a180060c091010e18003, 0x0⟩,
  ⟨4112, 3616, 4160, 0x2, 0x0, 0x0, 0x10000562c00608001a000848ef184dd490788a7eba, 0x800080000202040121a0b11104a88205013124820167, 0x0⟩,
  ⟨4160, 3648, 4160, 0x0, 0x0, 0x4000000000000000010163db61f436cb1ab07f6767ac0, 0x40003000260c6880046003ac8c010510ae09e4c533a7ee8, 0x800000004008000002040a15002024c4488211090126738165, 0x0⟩,
  ⟨4224, 1920, 4224, 0x0, 0x2, 0x8800009980c48304031c50ba6027ba0, 0x6840600e40600a0b9888002f00e1404032026e6a, 0x200006100880a0b00804608210010126000021, 0x0⟩,
  ⟨4240, 4000, 4288, 0x2, 0x0, 0x0, 0x44400380414203c0000802421048002f0041400030026e02, 0x880200821108a100108a0b00840200000010124000001, 0x0⟩,
  ⟨4288, 4032, 4288, 0x0, 0x0, 0x400004080000000000804f7bbf984c082440a18001a6005080, 0x40040000180706a74040044024b88c0007700e0000012004468, 0x4404028100290288002100004608200000126000021, 0x0⟩,
  ⟨5120, 3712, 16640, 0x1d, 0x2, 0x0, 0x0, 0x800000000000000088008201026d18062, 0x0⟩,
  ⟨6144, 3840, 6144, 0x0, 0x2, 0x400089800164019152714a4b91ccfcc850, 0x20000100010006206480a0a008a10921c68cee429dc4c5a, 0x10000005204212400a12ba040841c283000708016, 0x0⟩,
  ⟨6145, 4064, 6145, 0x0, 0x2, 0x40094002037b0104060110170710a4bb048fc8800, 0xc12623007a4008c2500040241008c009010204ea009cc0012, 0x802100310002081184a1000121082100000c081000608002, 0x0⟩,
  ⟨8192, 2560, 16384, 0xa, 0x10, 0x0, 0xa2893884780839181a5581bd80d927a408a314400060218367, 0x0, 0x0⟩,
  ⟨8193, 2784, 16386, 0x1a, 0x0, 0x0, 0xa30284840848102a00027926b33dc25e0605695032070461, 0x0, 0x0⟩,
  ⟨8196, 3904, 16386, 0xa, 0x0, 0x0, 0x10089b20a1c07308959488c02002b044a8253f4570f4929374, 0x0, 0x0⟩,
  ⟨8200, 3616, 16512, 0x1a, 0x0, 0x0, 0x1a00100101a4c00232001a300e790a206292270d38703, 0x0, 0x0⟩,
  ⟨8320, 2944, 16512, 0xa, 0x0, 0x0, 0xd40000000200000108408097162d50026, 0x0, 0x0⟩,
  ⟨8328, 4000, 16544, 0xa, 0x10, 0x0, 0x40088400010080408010081000000108002082060d10002, 0x0, 0x0⟩,
  ⟨8704, 3712, 16640, 0xa, 0x10, 0x0, 0x800000002201800000308685154948466, 0x0, 0x0⟩,
  ⟨16384, 3072, 16384, 0x0, 0x1, 0x107004b01ffff6bffdfc04c8562688a008d3fedf6dd4292473f, 0x0, 0x0, 0x0⟩,
  ⟨16385, 3296, 16386, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16386, 3872, 16386, 0x0, 0x0, 0x6a0d0cef7760f7a409496a93eaf9ef896ef2db5bc279b7572d7, 0x0, 0x0, 0x0⟩,
  ⟨16416, 3648, 16512, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16512, 3456, 16512, 0x0, 0x0, 0x2d39288d8359e3fbcc92edd0ff3ffbd4b4dd6b7eccfeaf39, 0x0, 0x0, 0x0⟩,
  ⟨16544, 4032, 16544, 0x0, 0x1, 0x8037a1308d809582f21f225090e73378d01008435ac03e8d10, 0x0, 0x0, 0x0⟩,
  ⟨16640, 3712, 16640, 0x0, 0x1, 0x18cc4baa7040395d2d6eb96bff2bdd471ba74aebf57fddacee, 0x0, 0x0, 0x0⟩
]
    pcs := pack8
    num := 203
    attNum := 203 }

set_option maxHeartbeats 1000000 in
private theorem shape8 : shapeOK 8 data8 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered8 : isSorted data8.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_8 : seedValid 8 data8 0 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed64_8 : seedValid 8 data8 64 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed128_8 : seedValid 8 data8 128 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed192_8 : seedValid 8 data8 192 11 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds8 : ∀ j < data8.num,
    coneOK 8 (data8.pcs.get j) = true ∧ checkedBans (data8.pcs.get j) = true ∧
      (j < data8.attNum → attendAll (data8.pcs.get j) = true) :=
  @seed_sound 8 data8 (@seed_join 8 data8 0 128 75 (@seed_join 8 data8 0 64 64 seed0_8 seed64_8) (@seed_join 8 data8 128 64 11 seed128_8 seed192_8))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_8 : allRange (rowValid data8) data8.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_8 : allRange (rowValid data8) data8.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_8 : allRange (rowValid data8) data8.rs 32 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v48_8 : allRange (rowValid data8) data8.rs 48 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v64_8 : allRange (rowValid data8) data8.rs 64 10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_8 : allRange (step1 data8) data8.rs 0 58 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s58_8 : allRange (step1 data8) data8.rs 58 9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s67_8 : allRange (step1 data8) data8.rs 67 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s68_8 : allRange (step1 data8) data8.rs 68 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s69_8 : allRange (step1 data8) data8.rs 69 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s70_8 : allRange (step1 data8) data8.rs 70 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s71_8 : allRange (step1 data8) data8.rs 71 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s72_8 : allRange (step1 data8) data8.rs 72 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s73_8 : allRange (step1 data8) data8.rs 73 1 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows8 : ∀ r ∈ data8.rs, rowValid data8 r = true :=
  allRange_sound (rowValid data8) data8.rs 74 (by decide) (allRange_join (rowValid data8) data8.rs 0 32 42 (allRange_join (rowValid data8) data8.rs 0 16 16 v0_8 v16_8) (allRange_join (rowValid data8) data8.rs 32 16 26 v32_8 (allRange_join (rowValid data8) data8.rs 48 16 10 v48_8 v64_8)))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps8 : ∀ r ∈ data8.rs, step1 data8 r = true :=
  allRange_sound (step1 data8) data8.rs 74 (by decide) (allRange_join (step1 data8) data8.rs 0 69 5 (allRange_join (step1 data8) data8.rs 0 67 2 (allRange_join (step1 data8) data8.rs 0 58 9 s0_8 s58_8) (allRange_join (step1 data8) data8.rs 67 1 1 s67_8 s68_8)) (allRange_join (step1 data8) data8.rs 69 2 3 (allRange_join (step1 data8) data8.rs 69 1 1 s69_8 s70_8) (allRange_join (step1 data8) data8.rs 71 1 2 s71_8 (allRange_join (step1 data8) data8.rs 72 1 1 s72_8 s73_8))))

private def pack9 : Packs :=
(.branch 94
(.branch 47
(.branch 23
(.branch 11
(.branch 5
(.leaf [⟨0x324a22000, 0x1bf559c89d2f, 0xa314e3, 0x1f190d03⟩, ⟨0xe6514000, 0x1e1d517beeec, 0xd6a2b9, 0x378f0503⟩, ⟨0x158020120, 0xb6b5954b5fe, 0x3d324, 0x13191513⟩, ⟨0x278000808, 0x1d9531b3af73, 0x3ebab, 0x5109250b⟩, ⟨0x330100404, 0xf7779deea53, 0x2ee8a, 0x110d0707⟩])
(.leaf [⟨0x4a6200004, 0x1bbca9f1746e, 0x14768b, 0x1f09050b⟩, ⟨0x258400808, 0x15fabe6b644d, 0x1877fc, 0x99098513⟩, ⟨0x43004100c, 0x14eaf73b9e95, 0x1c68da, 0x11190d0f⟩, ⟨0x4a8a00820, 0x112dbd3aba7a, 0xa3f78b, 0xd909070b⟩, ⟨0x612c20200, 0x197cfd5eca4e, 0xa3b2a4, 0x1f191503⟩, ⟨0x1598c8000, 0xb7b9d9f5e4a, 0xf9a2a5, 0x1f3d0503⟩]))
(.branch 6
(.leaf [⟨0x4c8680820, 0xc0d3ebe6893, 0x5e3ea6d, 0xf10b2523⟩, ⟨0x701c00080, 0xc9756f32de9, 0x1af4ef, 0x3d098503⟩, ⟨0x431040220, 0xedea7da764d, 0x3e48a, 0x150d0707⟩, ⟨0x160121080, 0x17f253d2bb97, 0x1a851e, 0x111d4d03⟩, ⟨0x321a02000, 0x14b5deacabbc, 0x1c5c5c, 0x5b091503⟩, ⟨0x700c2008, 0xffb715596b7, 0x358b4, 0x111d4513⟩])
(.leaf [⟨0x169294001, 0x1283f04ae4fc, 0x35f71e6b, 0x73ab050b⟩, ⟨0x61004020a, 0x199d4f47beae, 0x1e88e3, 0x11190d1b⟩, ⟨0x13a811008, 0x1c9b53f52fb1, 0xf5ad1b, 0x5d190d0b⟩, ⟨0x350100402, 0x1e9d995ad29f, 0x1c5d3b, 0x1119850b⟩, ⟨0x4a20002a0, 0xaef375af44b, 0x14766b, 0x1909270b⟩, ⟨0x430080218, 0x1f6f4a6616ae, 0x2fbda, 0x1129850f⟩])))
(.branch 12
(.branch 6
(.leaf [⟨0x13d000200, 0x17f472af670f, 0x18555c, 0x3d091503⟩, ⟨0xe9296900, 0x7fcce48e56c, 0x1727e731f, 0x9d9b9d03⟩, ⟨0x198410020, 0x1374e2b66a4f, 0x1f05b7, 0x55490583⟩, ⟨0x13e010008, 0x1cd6eef76e91, 0x1e9cd4, 0x5b0d0513⟩, ⟨0x25a000108, 0x1ed6fcdbe88d, 0x18728a, 0x17090707⟩, ⟨0x2ca500101, 0x191cf95df36e, 0xf53322, 0x1f191507⟩])
(.leaf [⟨0x454c40088, 0xffca57aea4f, 0x5c1949c, 0x1f0d0d13⟩, ⟨0x2e0300801, 0x9e4ef3bfc6a, 0xe3534c, 0x13290713⟩, ⟨0x310822002, 0x1caf5e3195af, 0x14659a, 0x15490d07⟩, ⟨0x74100410, 0xbfd9339976f, 0x146324, 0x13191513⟩, ⟨0x580011082, 0x12d98f5b9c9d, 0x1c68e3, 0x11191d0b⟩, ⟨0x16a201008, 0xad6ce851dfd, 0x1f66a6, 0x5d091543⟩]))
(.branch 6
(.leaf [⟨0x361006000, 0x189f17b37d51, 0x2eeeb, 0x19290d03⟩, ⟨0x648664240, 0x18bc5d4ed5fe, 0x2f45a324, 0x1f1f1513⟩, ⟨0xd0042022, 0x1ed5ba3bac65, 0x1872da, 0x110b0d0f⟩, ⟨0x510e80400, 0xffdac3ad657, 0x173453, 0x1f0d0d03⟩, ⟨0x25330c120, 0xf779427236f, 0x1eee9951c, 0x9d1f0d13⟩, ⟨0x4520a0100, 0x18aff43f176a, 0x2e4a1, 0x151d0703⟩])
(.leaf [⟨0x680f48200, 0x189c9dfd3f66, 0x38a5d88c, 0x3b1f1503⟩, ⟨0x4600c0088, 0x15faf7859eb5, 0x1872a2, 0x110f1507⟩, ⟨0xb0901010, 0xaf57e9eb98a, 0x18564b, 0x190b070b⟩, ⟨0x178080008, 0x11dff27f6a4c, 0x185ea2, 0x15190507⟩, ⟨0x510880402, 0xb6b7956467e, 0x1c568f, 0x190d0783⟩, ⟨0x130920020, 0x11bbd6375e53, 0x3eba6, 0x31590543⟩]))))
(.branch 23
(.branch 11
(.branch 5
(.leaf [⟨0x436800400, 0x189d15eaabde, 0x1477cc, 0x9b091503⟩, ⟨0x1ec200000, 0x1cab5e2f9fa2, 0x1770d5, 0x3d090503⟩, ⟨0x16d000101, 0x1ed531eb6e65, 0xc3a65b, 0x1f090d0b⟩, ⟨0x620800888, 0x18bd2afe1eae, 0x1c531a, 0x13091d07⟩, ⟨0x278020800, 0xd78ae7f6e6c, 0x1bd149, 0x310b0703⟩])
(.leaf [⟨0x261042080, 0x191ea1dd7d6b, 0x2e71c, 0x19191d03⟩, ⟨0x272022000, 0xbe3f16f9528, 0x2ef95, 0x510d2503⟩, ⟨0x704c00088, 0x163a9fcffc55, 0xdc238c, 0x57090713⟩, ⟨0x330900008, 0x1a57f54b2a7b, 0x1c5c64, 0x13190513⟩, ⟨0x4e2080001, 0xee49fbbdc4c, 0x1c6aa7, 0x15190583⟩, ⟨0x4300a0a00, 0xf6f2f2a746e, 0x17888b, 0x111d0f03⟩]))
(.branch 6
(.leaf [⟨0x2a8840080, 0x18972fcd2de9, 0x3da97, 0x350d8503⟩, ⟨0x5808080a0, 0x1362f9a9977e, 0x1e85ea, 0x15892507⟩, ⟨0x1600a2080, 0x1ade99ddf855, 0x3ec59, 0x114b0f03⟩, ⟨0x470041400, 0x11dd91949bd3, 0x2efa7, 0x11499503⟩, ⟨0xf0043000, 0x13abcbd6598a, 0x2fd8b, 0x11490f03⟩, ⟨0x642a68000, 0xffca999666f, 0x519330d, 0x1f3b0503⟩])
(.leaf [⟨0x311c06000, 0x1ce4f2fa2969, 0xe31bf9, 0xb3890703⟩, ⟨0x2c004a080, 0x1e5f355a645f, 0x170359, 0x112b0f03⟩, ⟨0x174022000, 0xc97ead2d5b9, 0x147de4, 0x91191503⟩, ⟨0xee004000, 0x1cab3e37d5a3, 0x1a82d6, 0x1f490503⟩, ⟨0x611c80800, 0x132fab3f786a, 0xa33f51, 0xb90d0703⟩, ⟨0x465440080, 0xb6b0f57dece, 0xf42664, 0x1f191503⟩])))
(.branch 12
(.branch 6
(.leaf [⟨0x630840008, 0x1af339de9c98, 0x146f52, 0x310d0507⟩, ⟨0x170082400, 0xf54a977667c, 0x37bf9, 0x11898703⟩, ⟨0x2b2802000, 0xf298fb757ca, 0x178c9c, 0x1d091503⟩, ⟨0x7a4b2000, 0xbe2f159996f, 0x28dd95e4, 0x9b9d1503⟩, ⟨0x291ac6300, 0x179bcadbe6a5, 0xc3a6614e1, 0x1f1f1f03⟩, ⟨0x584a00002, 0xa3f1d26fbb2, 0x17859f, 0x5d090583⟩])
(.leaf [⟨0x72020000c, 0xb53ec479ede, 0x187b73, 0x3109054b⟩, ⟨0x515800002, 0x1adcfa8ff84d, 0x3e4f2, 0x5d090507⟩, ⟨0x4ac254001, 0x8952efdbfa9, 0x2e1da8b4, 0x9d5d0513⟩, ⟨0xb0900820, 0x1d2d2e2fe86a, 0x2ff4b, 0x9129070b⟩, ⟨0x318c00008, 0x12fd623e9e9e, 0x35dca, 0xd3090507⟩, ⟨0x2e0042001, 0x1d6b1e565c5f, 0x3dc5a, 0x110b0d07⟩]))
(.branch 6
(.leaf [⟨0x524020084, 0xa3f95251777, 0x1c6d6b, 0x5129250b⟩, ⟨0x70100828, 0xb6b795494fe, 0x3d8e3, 0x11190d1b⟩, ⟨0x620840009, 0xecff1bcd6b4, 0x185517, 0x15190587⟩, ⟨0x65000080a, 0x1d8d91b9ca57, 0x178d65, 0x11092533⟩, ⟨0x341602001, 0x10aa72f4d5f3, 0x1ebc5f, 0x5b090d83⟩, ⟨0xea2000a0, 0x10be6adca9ab, 0x1ed7ba, 0x79098507⟩])
(.leaf [⟨0x2c8240002, 0x1ed90e479f9d, 0x37792, 0x590d0507⟩, ⟨0x338000404, 0x1dbdac3ade53, 0x2fcba, 0x15098507⟩, ⟨0x641c00801, 0x15abd67f4c4d, 0xdc72a7, 0x97091583⟩, ⟨0x320900088, 0xcd7a2f52bf1, 0x3e67c, 0x190b8513⟩, ⟨0x740400009, 0xea657cbdf8b, 0x1c6a6e, 0x13090563⟩, ⟨0x79404820, 0x1f64fa27a36e, 0x51cb523, 0x1f19150b⟩])))))
(.branch 47
(.branch 23
(.branch 11
(.branch 5
(.leaf [⟨0x2c8000803, 0x14f9933e9634, 0x147537, 0x150915c3⟩, ⟨0x470000828, 0xb752f276eea, 0x1770e3, 0x11090d1b⟩, ⟨0x682808001, 0x18b97cdcfcab, 0x2f6aa, 0x1d290507⟩, ⟨0x1c000a0a0, 0x1c2772373a67, 0x1a8532, 0x110d5507⟩, ⟨0x278040008, 0xf15a9ff232b, 0x1c5d64, 0x31190513⟩])
(.leaf [⟨0x2986c8e08, 0x15bfc6936a43, 0x6bd728de6a, 0x972fa707⟩, ⟨0x6a2000084, 0x17798ab12acf, 0x3ebdb, 0x91090d0b⟩, ⟨0x321100005, 0x19d5ea37287b, 0x187725, 0x19190533⟩, ⟨0x5200202a0, 0x10f67e4b2d6b, 0x18797a, 0x1119a507⟩, ⟨0xd4042002, 0x1e2a53cbbf8d, 0x3e3ab, 0x1349250b⟩, ⟨0x151082002, 0x18ad3b2bf56e, 0x1e871b, 0x19190d0b⟩]))
(.branch 6
(.leaf [⟨0x642600008, 0x9cce526ebfa, 0x146ccb, 0x5b09050b⟩, ⟨0xe80400a0, 0x1bac556bf74e, 0x17872c, 0x19192513⟩, ⟨0x1d8080100, 0xe2f5adefb8c, 0x147c49, 0x130b0703⟩, ⟨0xd0002920, 0x18c47a7cfd6c, 0x1a8733, 0x11095d0b⟩, ⟨0x19040a220, 0x1ead5aeebe4e, 0xc2af8a, 0x15894707⟩, ⟨0x15000a028, 0x14cbda3d95b5, 0x372e7, 0x110b0d93⟩])
(.leaf [⟨0x260300808, 0x1ad53a2e3c7d, 0x375cb, 0x1589070b⟩, ⟨0x16c200008, 0x15ccf9b09abe, 0x185c52, 0x57090507⟩, ⟨0xf0100820, 0x13dc9d3a6a5f, 0x1f51ca, 0x11890707⟩, ⟨0x510820120, 0xadf0e7d358d, 0x1c6f9b, 0x91490d0b⟩, ⟨0x1dc400000, 0x14abe23e1fb3, 0x3ead5, 0x3d090503⟩, ⟨0x550400420, 0x162c576eebcc, 0x35fbb, 0x5109850b⟩])))
(.branch 12
(.branch 6
(.leaf [⟨0x155900100, 0xf67d4279f6e, 0xf414d3, 0x1f0d0d03⟩, ⟨0x2c0442080, 0x13a6cddafc0a, 0x178eac, 0x910d3503⟩, ⟨0x150100520, 0x1ade739f72d5, 0x3e4e2, 0x110d1d07⟩, ⟨0x13c900400, 0xf4fcddeea8c, 0x1bd68b, 0x3d0b0d03⟩, ⟨0x590000320, 0xecd4f5af68c, 0x187aff, 0x11098d83⟩, ⟨0x1a4002005, 0xf657a3efa66, 0x178722, 0x19091517⟩])
(.leaf [⟨0x339800000, 0x11f8757ed2b4, 0x146f8f, 0xd3090503⟩, ⟨0x4c35840a0, 0x8025ddbbd62, 0x1afe8cf7c, 0x97b98513⟩, ⟨0x2a0100a80, 0xedeb77a7655, 0x37866, 0x11195703⟩, ⟨0x330802008, 0x1a7b59d6445f, 0x1c6a9a, 0x15090d07⟩, ⟨0x534800400, 0x113b7bd52c7c, 0x1c6acc, 0x1b091503⟩, ⟨0x435800800, 0x13a273e7776a, 0x3e4ee, 0x3d094503⟩]))
(.branch 6
(.leaf [⟨0x368200400, 0xb57d1cd687d, 0x1e8cd1, 0x1d090703⟩, ⟨0x4a6200200, 0xafc66466edd, 0x2e5cb, 0x97090d03⟩, ⟨0xf0140020, 0xaef664efc21, 0x3ea7b, 0x118b050b⟩, ⟨0x561004020, 0x1744b9a99a06, 0x1b8bbc, 0x51890513⟩, ⟨0x1aca04000, 0xe7b917e2e75, 0xa35dcc, 0xf3190503⟩, ⟨0x349208000, 0xffda231176f, 0x354f6, 0x5d490503⟩])
(.leaf [⟨0x130100424, 0x1ee571fa9edc, 0x3d862, 0x11190717⟩, ⟨0x623200200, 0x1af6a7b15e4e, 0x35599, 0x5d090703⟩, ⟨0x710800500, 0x89febde45a8, 0x146e5d, 0x13092d03⟩, ⟨0x253202100, 0x1e9f4b46c5b7, 0x1aa65c, 0x1f091d03⟩, ⟨0x319514001, 0xd0330a6177a, 0x3dcb7de5, 0xd5d90523⟩, ⟨0x616808400, 0xf4f8c65196f, 0xe32f71, 0xb5490703⟩]))))
(.branch 24
(.branch 12
(.branch 6
(.leaf [⟨0x640024900, 0x167a5e5f6e8d, 0x37899, 0x111d0f03⟩, ⟨0x531001004, 0x84daf72d7ca, 0x2ee8c, 0x15090713⟩, ⟨0x2a8a00800, 0xf75af224e6a, 0x35af1, 0x79090703⟩, ⟨0x4d6000100, 0x15b4a7dbcc4d, 0x1a8f54, 0x35091503⟩, ⟨0x360222000, 0x1899ead1bea9, 0x1b8b95, 0x510d2503⟩, ⟨0x260042480, 0xfa26ee7742c, 0x18595e, 0x11196d03⟩])
(.leaf [⟨0x16c220000, 0xf4f4c57688f, 0x1f0eed, 0xb9290503⟩, ⟨0x650020802, 0xc9da57aabf9, 0x147ca2, 0x110d1507⟩, ⟨0x496000104, 0x1b99ea77d4c1, 0x2ec74, 0x53094513⟩, ⟨0x6c0440080, 0x12a9d626d3bb, 0x3ebd6, 0x910d4503⟩, ⟨0xdc400800, 0x8b55e976bf9, 0x178394, 0x57091503⟩, ⟨0x5a0080201, 0xa15f1ba6afa, 0x2efdb, 0x11890d0b⟩]))
(.branch 6
(.leaf [⟨0x680258000, 0xeadd17a667d, 0x3d337, 0x13d90503⟩, ⟨0x430051008, 0xb687d1d52de, 0x2f2ad, 0x110f2523⟩, ⟨0x5c0080180, 0x10a97bd59bba, 0x1f50be, 0x110dc503⟩, ⟨0x720014008, 0x1dbaa5d3dc4b, 0x3ea7a, 0x118b0507⟩, ⟨0x170180008, 0x8eb5e351dfc, 0x3eb13, 0x111d050b⟩, ⟨0x613800100, 0x14e8b33915fd, 0x2e57b, 0xb5090d03⟩])
(.leaf [⟨0x4e00c4000, 0x139b93e5fc15, 0x170e6c, 0x113b0503⟩, ⟨0x565000001, 0x1742d4a5ea17, 0x1c6bf4, 0xd1090513⟩, ⟨0x61a434000, 0x1ad9d9d1b2bd, 0xf8ac54, 0x571f0503⟩, ⟨0x466562480, 0x1ac6630082bd, 0xbbe4f9cee, 0x5dcb6d03⟩, ⟨0x642024100, 0x1e9f9466d2f7, 0x35716, 0x191d4503⟩, ⟨0x329854820, 0x1d8d8d7a9f10, 0x147bd1f62, 0xb5ab1507⟩])))
(.branch 12
(.branch 6
(.leaf [⟨0x13c496c00, 0x8fd1f2e1f6e, 0xdc34655a3, 0x1f3d5d03⟩, ⟨0x780800101, 0xcc5e6739faa, 0x147c6e, 0x13092543⟩, ⟨0x1a0901001, 0x15cbbc5bfc8d, 0x1f064a, 0x190b0707⟩, ⟨0x74000400a, 0xbfd632694e6, 0x185f5f, 0x1129058b⟩, ⟨0x1d4100100, 0xef95109a3b7, 0x1ee1cc, 0x910b1503⟩, ⟨0x23b800000, 0xc9eacde75a9, 0x2eb97, 0xf5090503⟩])
(.leaf [⟨0x74140400, 0x1ad653d17c0d, 0x1f033f, 0x13998503⟩, ⟨0x3a8000005, 0x11dc7d9cea93, 0x37ad7, 0x19090587⟩, ⟨0x154520000, 0x1ed653c66e15, 0x1b83e7, 0x93990503⟩, ⟨0x692c00000, 0x11efcd7e1956, 0x35f91, 0x57090503⟩, ⟨0x4908c8000, 0x149abcce7995, 0x3e2b1, 0x134f0503⟩, ⟨0x4b4040004, 0xe4c56e5e3d5, 0x146f7c, 0x31890513⟩]))
(.branch 6
(.leaf [⟨0x339800000, 0x149e32b94adf, 0x3ddf1, 0xd3090503⟩, ⟨0x647004002, 0x1d1c1c47cf6e, 0xc29cca, 0x5b0b0507⟩, ⟨0x660040401, 0x1ecce62d6e45, 0x147c7b, 0x110b850b⟩, ⟨0x5c4000180, 0xa5e50767a0e, 0x1b8bbb, 0x51098d03⟩, ⟨0x398008200, 0x1e3b73371e94, 0x37bbf, 0x51898503⟩, ⟨0x2c6524000, 0x1367e23d1f6b, 0xf51ca6, 0x575d0503⟩])
(.leaf [⟨0x4c6208000, 0x1f686b17d296, 0x2fe5c, 0x9b190503⟩, ⟨0x5c4008001, 0xee25766d7e6, 0x37b97, 0x510d0583⟩, ⟨0x701a08000, 0x15ab91fdbe74, 0x1f02ed, 0x3b290503⟩, ⟨0x5a0880001, 0x1f4ee552ea99, 0x146f8a, 0x510b0507⟩, ⟨0x31551651c, 0x1d66bd079c23, 0x177375299ad6, 0x732f2f4f⟩, ⟨0x465240000, 0xbf563d9cc6f, 0x185651, 0x1f0b0503⟩]))))))


private def data9 : Data :=
  { triplePts := 4064
    actions := [(0xab9876543210, 0xdebc9a876534210), (0xba8976543210, 0xcbeda9785643210), (0xab8976543210, 0xbcde9a785634210), (0x98ba75643210, 0xecdb87a94365120), (0x89ba75643210, 0xcebd78a94356120), (0x98ab75643210, 0xdbec879a3465120), (0x89ab75643210, 0xbdce789a3456120)]
    rs := [
  ⟨0, 0, 0, 0x0, 0x7f, 0x80000000000000000000000000000000000000000000000, 0x80000240000000000000008000004000000000001000000, 0x84000360000080010000008000046008000029001020402, 0xac6443640889d651929020824c16e39804382d4358a9f23⟩,
  ⟨1, 224, 1, 0x0, 0x7f, 0x1000000, 0x8000020002, 0x440080428090348a9323, 0x40010020000460e2841c263016dec6ee7ffadd7bfd⟩,
  ⟨2, 800, 4, 0x78, 0x7, 0x0, 0x20523, 0x10000000000000001004624903a8dbfef, 0x101200080cac371802bb3c2fbb47d9fd7f7e8f5⟩,
  ⟨4, 3136, 4, 0x0, 0x7, 0x1000003, 0x10a0467, 0x1000000000001020101531a907bbcfffc, 0x10000000c00a3f08a69f3de7f1d7dbf977779de⟩,
  ⟨6, 3936, 6, 0x0, 0x7f, 0x4000000000000000002, 0x20023, 0x4410000880000c01000010c000100047600008849128, 0x40080c0090a220060928030882bc1c27a046c0a80574010⟩,
  ⟨8, 1056, 64, 0x7d, 0x2, 0x0, 0x28008008b19, 0x80000000000000012000000000c00030184e22f71e4695, 0x2000000001810090710a1d5f5008400dbfd388262ab74f⟩,
  ⟨16, 2080, 64, 0x78, 0x2, 0x0, 0x8000004000002001019300954, 0x80200108000000000000000006d6fa386172a54b2883, 0x8004011748c0801b118d4a56d89f3815cb9a0a462⟩,
  ⟨32, 320, 64, 0x6, 0x1, 0x0, 0x800000200420008102105fbc9, 0x400000000000001000020010080dbe09029fa265c6c90, 0x4916195383809abdbd1e9a0174a⟩,
  ⟨40, 1376, 80, 0x77, 0x8, 0x0, 0x240801e80a401, 0x4000000000001a05a215e08064e388445, 0x200000001001c23c008421ba57a240300440⟩,
  ⟨48, 2400, 80, 0x2e, 0x40, 0x0, 0x1080028000d16, 0x200001004ac115810e2860b8b8, 0x20000008000408c14194182819b1852aa925449a⟩,
  ⟨64, 576, 64, 0x0, 0x1, 0x80000000000000010100329fc, 0x80000020270502a3e20fdf290, 0x808002020202600080804469991887b4bd75b0e17, 0x100000000200000540085a14a909b6184dcbac57e0a2646⟩,
  ⟨72, 1632, 80, 0x11, 0x40, 0x0, 0x8000000000000000040c00020082055e99a, 0x2001000aa084b5090d80cbc3c1bbd, 0x22108885537818e204b09501247d2296⟩,
  ⟨80, 2656, 80, 0x0, 0x8, 0x182f66c, 0x4000000080000620020002a4a06902d34, 0x10000000008a102c1290e316bc53b38f9, 0x80040008a0004524ca9888c123681162403524d4⟩,
  ⟨128, 384, 1024, 0x7e, 0x1, 0x0, 0x20000000000020000000000481505e0888880880c1, 0x4000001120812d2812c47a2f904f4151166890, 0x2001002191011c59a89557441f14052b13800e2a912f⟩,
  ⟨132, 3520, 1026, 0x7e, 0x1, 0x0, 0x80100a8082088461, 0x41802001000031290025d70b051ba8aab4, 0x11104040681c3150802e13c2151d318086622094⟩,
  ⟨136, 1440, 1088, 0x7f, 0x0, 0x0, 0x80000000000008000000100000019001d00008800492, 0x4010840000000124298342181c406d8145bb8, 0x804210804101984d75618000ba9512a0015719a⟩,
  ⟨144, 2464, 1088, 0x7e, 0x0, 0x0, 0x464a0806c02443, 0x100040000000011006a28762a56c04655bab809, 0x82000000c00a1b5180a98c65a3a102a0075e00e⟩,
  ⟨192, 960, 1032, 0x7e, 0x1, 0x0, 0x4000000800844884b2, 0x405000001004811000a2912c947d4341bbd, 0x400080000010020829a15b7292c257183122047d0096⟩,
  ⟨200, 2016, 1096, 0x7f, 0x0, 0x0, 0x8000000000000c000000000000019001400800000092, 0x3044082000010c210380000c00490141bb8, 0x280000a03402080602d880535210000000110000150092⟩,
  ⟨208, 3040, 1096, 0x7e, 0x0, 0x0, 0x40080804800400, 0x402008000800404800001301aa800402802004244381809, 0x118000008102098a20001a01a0880c00208102200350004⟩,
  ⟨256, 640, 1024, 0x78, 0x1, 0x0, 0x2000002000080002022228128dcfb9319085, 0x40000211810482120a869280882850ba83e5851510a15, 0x4000000141160c400eac54c5480d0459801960003748⟩,
  ⟨260, 3776, 1026, 0x78, 0x1, 0x0, 0x8000008000000412000a200090c15d31000647, 0x1011002c0990211ed0aa042bf090167bb43bcc, 0x2180040042f2884a00466b18443b003571c8⟩,
  ⟨264, 1696, 1088, 0x79, 0x0, 0x0, 0x4008534a0a4401ac0b, 0x800c20800000a1a041255f1a2a4720887d, 0x140001006501090003c00c22f3d402a40616458⟩,
  ⟨272, 2720, 1088, 0x78, 0x0, 0x0, 0x2000800134e40b81001a6, 0x100900000481001837339840017b04638d090b8, 0x22000054400a04865c46c056098e51918402a0540098⟩,
  ⟨288, 960, 1032, 0x78, 0x1, 0x0, 0x2800a0aa20d481901ac0a, 0x8802003c3a1c00003386c0af0a838, 0x4582440a5018810910c2880314418⟩,
  ⟨296, 2016, 1096, 0x79, 0x0, 0x0, 0x50000208000000a400, 0x8000000004400890010281a0400016182002208000, 0x109000442409002801002002400800030002000200400⟩,
  ⟨304, 3040, 1096, 0x78, 0x0, 0x0, 0x14022001800010c0018000002, 0x1200000003a1801014311000095000408408038, 0x1b002000000000845806400401081091040080000018⟩,
  ⟨512, 1152, 1024, 0x5, 0x2, 0x0, 0x100000840010021800084883b70e6e25627930891c, 0xa000408106800c40465291c424f66a84d2930072290, 0x80002500110000d10100003088102904854a00224⟩,
  ⟨514, 1952, 1026, 0x5, 0x2, 0x0, 0x200004000000112109011a4c0183113433c68604, 0x204a0000004143201814e24e04220d008211253aac3ac0, 0x10000200000000904540200000821180180394e40094⟩,
  ⟨528, 3232, 1032, 0x5, 0x2, 0x0, 0xa88000059c2888b6d2c106f302db0, 0x502c80430688513d962ac61212c2128f8, 0x4492000801005b800408883540b0⟩,
  ⟨544, 1472, 1088, 0x7, 0x0, 0x0, 0x20800009802b20b69080234528f9c, 0x204103541d911d16008200e24640958, 0x10000800800100000800154010⟩,
  ⟨560, 3552, 1096, 0x7, 0x0, 0x0, 0x8000002080000108b700b21080020000990, 0x80000000000400250026440d111514004000820200818, 0x1100000000000000408c0000001000100000800054010⟩,
  ⟨576, 1728, 1088, 0x5, 0x0, 0x0, 0x80000000800002a41e908810c37626a90252c, 0x20000004000502c40116c89d4108608e71632a0b3168, 0x100840800000001304344340110004⟩,
  ⟨592, 3808, 1096, 0x5, 0x0, 0x0, 0x44000000080000010800000001c000010c200042102520, 0x2120000000000502480214eca90000200c212100012068, 0x1100000004201081004002800880000300012040110000⟩,
  ⟨1024, 2176, 1024, 0x0, 0x2, 0x1000000800000000080000000008420487fe7f090c, 0x40020d40183f49c426eac84126e022dc75838591c, 0x2000008a856203810004c0e000604de953871e880054c07, 0x900a014100431201000011001003002c14a880441⟩,
  ⟨1026, 2976, 1026, 0x0, 0x2, 0x8000c3ed5509092c, 0x424801408036c9114a5d9fb510e0135b55218070c, 0x1004010a81243098e28705686f00900453d31a900290d6c, 0x1000100820600c02160500000108008102c83421140d4⟩,
  ⟨1032, 3232, 1032, 0x0, 0x2, 0xb3f496b2f970f, 0x2000000000a000020613597495164833d8d5eddd70b, 0x200000901104405094cb085a55df9808803cd50d, 0x10200000a0102044402000800020168042594485⟩,
  ⟨1056, 2496, 1088, 0x2, 0x0, 0x0, 0x100080373840496083716b4ed7d30f, 0x102000010a0028421c80cc41cbb16a00bcd14d, 0x500000008010005040889140c0⟩,
  ⟨1064, 3552, 1096, 0x2, 0x0, 0x0, 0x22020100002400000021e0106040208231004ed08001, 0x10000000442006c00200108008004c01ca100000388005, 0x4001000004011001800802008100040100000⟩,
  ⟨1088, 2752, 1088, 0x0, 0x0, 0x2044727ffca00ff229e33, 0x8000000000404000f43821e947cf5b64214c94dee4de12, 0x200100241000080045018c71ddad19ec80080241c33, 0x1000000002000000241208004000148170000e804a400490⟩,
  ⟨1096, 3808, 1096, 0x0, 0x0, 0x7bfd4f388002c209203, 0x80000000842001122354106095144010c041c44d202, 0x100010000100000600d411c2085a5092880080241001, 0x130002000000201230454000008000a0040000400080⟩,
  ⟨2048, 1280, 16384, 0x77, 0x8, 0x0, 0x14020532424c520c6e86165a5c0718b8257b44, 0x4420902182e485001a0242c8104e39701d6082, 0x20000000404000010008c00b840a0080444⟩,
  ⟨2049, 1504, 16385, 0x77, 0x8, 0x0, 0x20004000012010c610800130a3a3224be007049242b7806, 0x40b34004a5109200002a18819a03204900d96007, 0x4000000000010008e00200020092004⟩,
  ⟨2064, 3360, 16416, 0x7f, 0x0, 0x0, 0x643001000000010282002204c1251941301f4, 0x1002004005814010cc01040084a12482004fb051d0d900e1, 0x40044008000008000008440805100d4⟩,
  ⟨2112, 1856, 16416, 0x77, 0x0, 0x0, 0x4041001008000308002e42004d061894247eb0, 0x1040000004005504c4000ec2080c8a08c06422e8, 0x808000000002000c00000024d0⟩,
  ⟨2128, 3936, 16424, 0x77, 0x8, 0x0, 0x4861001849400000002000204d0210840000b0, 0x4840c164a008090500c4010080000c0000c00000e0, 0x80000005009000008020000000000000d0⟩,
  ⟨2304, 1920, 16896, 0x7f, 0x0, 0x0, 0x200800000000003a0002a058c650940113e6, 0x11420000802200084201880005c9e50500182ed, 0x10000000800400000014008c00800100d8⟩,
  ⟨2320, 4000, 16928, 0x7f, 0x0, 0x0, 0x100000088000100500000001020000200000600100001a0, 0x2000101258000400004008420008000048000100000a0, 0x10000000000400800000800000840000000090⟩,
  ⟨3072, 3456, 16896, 0x77, 0x0, 0x0, 0x104030460e20440810221e12, 0x2000802400c08044401842907ec80880a0806b, 0x40000440000100018000c00800004d0⟩,
  ⟨3136, 4032, 16928, 0x77, 0x0, 0x0, 0x420020000010201e10, 0x400000000c00000400000842000c880000200020, 0xc0040000490⟩,
  ⟨4096, 2304, 16384, 0x2e, 0x40, 0x0, 0x840b1e20422228000c88800021e5a0e9270ec728c, 0x604103800006d04210002c8ff0034ea26492480, 0x0⟩,
  ⟨4097, 2528, 16385, 0x2e, 0x40, 0x0, 0x40000810080003c000340040803108220489610142402ba, 0x901000100851408116f80c401108000008c00c41000c0, 0x0⟩,
  ⟨4104, 3360, 16416, 0x6e, 0x0, 0x0, 0x100810010ad010210400008c19c50ea8b24cdf29b, 0x8004204ad0140850405401880a2e08505d, 0x0⟩,
  ⟨4160, 2880, 16416, 0x2e, 0x0, 0x0, 0x4230044c4008000800a3802943076cb30d9702e, 0x1800002131466a85254840050089882b04baa59304d, 0x0⟩,
  ⟨4168, 3936, 16424, 0x2e, 0x40, 0x0, 0x20001011200408420820100003800941040080009700a, 0x40000030021045a04a5004081000500280082808100d, 0x0⟩,
  ⟨4352, 2944, 16896, 0x6e, 0x0, 0x0, 0x10200060000000001818408a2acad84421b6a5, 0x4100040040012802e2298484e8130d5, 0x0⟩,
  ⟨4360, 4000, 16928, 0x6e, 0x0, 0x0, 0x1100004080810010282000000000104088400a8004000000, 0x10000000000800c300000000810400401080806000055, 0x0⟩,
  ⟨4608, 3456, 16896, 0x2e, 0x0, 0x0, 0x0, 0x1300000000000280101000010108208230012a892008, 0x0⟩,
  ⟨4672, 4032, 16928, 0x2e, 0x0, 0x0, 0x0, 0x280001000000108008230412a092008, 0x0⟩,
  ⟨8192, 1536, 16384, 0x11, 0x40, 0x0, 0x1800084827358667f47dd80ac407a67e66a6fba8d1f015, 0x0, 0x0⟩,
  ⟨8193, 1760, 16385, 0x11, 0x40, 0x0, 0x420180006c34a84b08455514b5048a01c49690820200f0, 0x0, 0x0⟩,
  ⟨8208, 3616, 16416, 0x51, 0x0, 0x0, 0x22821c2400930000295e569a627e5b64c32447, 0x0, 0x0⟩,
  ⟨8224, 1856, 16416, 0x11, 0x0, 0x0, 0x320012002010001308c06708100c6983f0496e8170df, 0x0, 0x0⟩,
  ⟨8240, 3936, 16424, 0x11, 0x40, 0x0, 0x2155101200001404b28a8001001a084800400928012006, 0x0, 0x0⟩,
  ⟨8320, 1920, 16896, 0x51, 0x0, 0x0, 0x108002000b044212605904048c49466cac80488a403, 0x0, 0x0⟩,
  ⟨8336, 4000, 16928, 0x51, 0x0, 0x0, 0x20210240022000000484080600a0004000400, 0x0, 0x0⟩,
  ⟨9216, 3712, 16896, 0x11, 0x0, 0x0, 0x9090005d600604cf4cca0f73c12482e83704d8e9bd01f, 0x0, 0x0⟩,
  ⟨9248, 4032, 16928, 0x11, 0x0, 0x0, 0x216000000000000090008063080008208370490e81000f, 0x0, 0x0⟩,
  ⟨12288, 3840, 18432, 0x33, 0x4c, 0x0, 0x101200200000124202003400840080218010000410840a, 0x0, 0x0⟩,
  ⟨12289, 4064, 18433, 0x33, 0x4c, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16384, 2560, 16384, 0x0, 0x8, 0x4000000000800100777fffffdf84009c674a6fe7f29fc, 0x0, 0x0, 0x0⟩,
  ⟨16385, 2784, 16385, 0x0, 0x8, 0x4000022004004763feb87963dda3b8fb9b61e728c1e107, 0x0, 0x0, 0x0⟩,
  ⟨16392, 3616, 16416, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16416, 2880, 16416, 0x0, 0x0, 0x800002ffc9f08ef5e9e235ff79e3ebed3f4fe3ff0, 0x0, 0x0, 0x0⟩,
  ⟨16424, 3936, 16424, 0x0, 0x8, 0x2000480082ff52d9048450288036606124c3e1240820440, 0x0, 0x0, 0x0⟩,
  ⟨16512, 2944, 16896, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16520, 4000, 16928, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0⟩,
  ⟨16896, 3712, 16896, 0x0, 0x0, 0x58c57f763f4f43bf7c7d6fafad7be7fded8d4abffff, 0x0, 0x0, 0x0⟩,
  ⟨16928, 4032, 16928, 0x0, 0x0, 0x150a8069c9f7abf8fc20a64494225ad38e7c8e9054221ff0, 0x0, 0x0, 0x0⟩,
  ⟨18432, 3840, 18432, 0x0, 0x4c, 0x4111161608005e0391bafd63ef81997783714d2eb9ad0f, 0x0, 0x0, 0x0⟩,
  ⟨18433, 4064, 18433, 0x0, 0x4c, 0xb97a063600005643d6983923c88198731361452881a107, 0x0, 0x0, 0x0⟩
]
    pcs := pack9
    num := 189
    attNum := 189 }

set_option maxHeartbeats 1000000 in
private theorem shape9 : shapeOK 9 data9 = true := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered9 : isSorted data9.rs = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed0_9 : seedValid 9 data9 0 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed64_9 : seedValid 9 data9 64 64 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem seed128_9 : seedValid 9 data9 128 61 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds9 : ∀ j < data9.num,
    coneOK 9 (data9.pcs.get j) = true ∧ checkedBans (data9.pcs.get j) = true ∧
      (j < data9.attNum → attendAll (data9.pcs.get j) = true) :=
  @seed_sound 9 data9 (@seed_join 9 data9 0 64 125 seed0_9 (@seed_join 9 data9 64 64 61 seed64_9 seed128_9))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v0_9 : allRange (rowValid data9) data9.rs 0 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v16_9 : allRange (rowValid data9) data9.rs 16 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v32_9 : allRange (rowValid data9) data9.rs 32 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v48_9 : allRange (rowValid data9) data9.rs 48 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v64_9 : allRange (rowValid data9) data9.rs 64 16 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
private theorem v80_9 : allRange (rowValid data9) data9.rs 80 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s0_9 : allRange (step1 data9) data9.rs 0 71 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s71_9 : allRange (step1 data9) data9.rs 71 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s73_9 : allRange (step1 data9) data9.rs 73 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s74_9 : allRange (step1 data9) data9.rs 74 3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s77_9 : allRange (step1 data9) data9.rs 77 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s78_9 : allRange (step1 data9) data9.rs 78 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s79_9 : allRange (step1 data9) data9.rs 79 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
private theorem s80_9 : allRange (step1 data9) data9.rs 80 1 = true := by decide +kernel

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows9 : ∀ r ∈ data9.rs, rowValid data9 r = true :=
  allRange_sound (rowValid data9) data9.rs 81 (by decide) (allRange_join (rowValid data9) data9.rs 0 48 33 (allRange_join (rowValid data9) data9.rs 0 16 32 v0_9 (allRange_join (rowValid data9) data9.rs 16 16 16 v16_9 v32_9)) (allRange_join (rowValid data9) data9.rs 48 16 17 v48_9 (allRange_join (rowValid data9) data9.rs 64 16 1 v64_9 v80_9)))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps9 : ∀ r ∈ data9.rs, step1 data9 r = true :=
  allRange_sound (step1 data9) data9.rs 81 (by decide) (allRange_join (step1 data9) data9.rs 0 77 4 (allRange_join (step1 data9) data9.rs 0 73 4 (allRange_join (step1 data9) data9.rs 0 71 2 s0_9 s71_9) (allRange_join (step1 data9) data9.rs 73 1 3 s73_9 s74_9)) (allRange_join (step1 data9) data9.rs 77 2 2 (allRange_join (step1 data9) data9.rs 77 1 1 s77_9 s78_9) (allRange_join (step1 data9) data9.rs 79 1 1 s79_9 s80_9)))


set_option maxHeartbeats 8000000 in
private theorem finalProof :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  change ColorRange 7 16
  intro i hlo hhi label hv
  have hp : ∃ p : Prof, profile p = i := ⟨⟨i - 7, by omega⟩, by simp [profile]; omega⟩
  obtain ⟨p, rfl⟩ := hp
  fin_cases p
  · exact profile_sound 0 data0 shape0 ordered0 seeds0 rows0 steps0 label hv
  · exact profile_sound 1 data1 shape1 ordered1 seeds1 rows1 steps1 label hv
  · exact profile_sound 2 data2 shape2 ordered2 seeds2 rows2 steps2 label hv
  · exact profile_sound 3 data3 shape3 ordered3 seeds3 rows3 steps3 label hv
  · exact profile_sound 4 data4 shape4 ordered4 seeds4 rows4 steps4 label hv
  · exact profile_sound 5 data5 shape5 ordered5 seeds5 rows5 steps5 label hv
  · exact profile_sound 6 data6 shape6 ordered6 seeds6 rows6 steps6 label hv
  · exact profile_sound 7 data7 shape7 ordered7 seeds7 rows7 steps7 label hv
  · exact profile_sound 8 data8 shape8 ordered8 seeds8 rows8 steps8 label hv
  · exact profile_sound 9 data9 shape9 ordered9 seeds9 rows9 steps9 label hv

end E19ThreeToSevenTriples

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  E19ThreeToSevenTriples.finalProof
