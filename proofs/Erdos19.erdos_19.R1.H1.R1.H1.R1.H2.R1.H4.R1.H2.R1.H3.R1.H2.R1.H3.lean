import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
The two-triple profiles admit direct eight-color certificates. A row records
the mutually disjoint outer lines attached to one frame point.
-/
namespace E19TwoTriples
open Finset
open scoped Classical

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
    exact (sum_congr rfl fun m hm => by rw [hc m hm]).le.trans hcost

private theorem disjoint_check (ms : List Nat) (acc : Nat)
    (ha : ∀ m ∈ ms, m &&& acc = 0) (hp : ms.Pairwise (fun a b => a &&& b = 0)) :
    pairwiseDisjoint ms acc = true := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    rw [List.pairwise_cons] at hp
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq]
    refine ⟨ha _ List.mem_cons_self, ih _ ?_ hp.2⟩
    intro b hb
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.and_comm b m]
    exact ⟨hp.1 _ hb, ha _ (List.mem_cons_of_mem _ hb)⟩

private theorem crossMasks_shape :
    ∀ m ∈ crossMasks, ∃ x y : Point, x ∉ outer ∧ y ∈ outer ∧ m = encode12 {x,y} := by
  have h : crossMasks.all (fun m => (List.finRange 12).any (fun x =>
      (List.finRange 12).any (fun y => x.val < 5 && 5 ≤ y.val && m == encode12 {x,y}))) = true := by
    decide +kernel
  intro m hm
  simpa [List.any_eq_true, outer, and_assoc] using List.all_eq_true.mp h m hm

private theorem crossMasks_nodup : crossMasks.Nodup := by decide +kernel

private theorem result_color (bs : List Nat) (hb : ∀ m ∈ bs, m < 4096)
    (h : ∃ R, R ⊆ cross (stateOf12 bs) ∧ Fits (cross (stateOf12 bs) \ R) 4 ∧
      ∃ c : ↑(base ∪ stateOf12 bs ∪ crossPairs R) → Fin 8, Proper c) :
    ∃ colors, checkColors bs colors = true := by
  obtain ⟨R,hR,hfit,c,hc⟩ := h
  let S := base ∪ stateOf12 bs ∪ crossPairs R
  let cls (i : Fin 8) := (S.attach.toList.filter (fun a => c a == i))
  let colors := (List.finRange 8).map (fun i => (cls i).map (fun a => encode12 a.val))
  have hcls (i : Fin 8) (a : S) : a ∈ cls i ↔ c a = i := by simp [cls]
  have hmem (a : Block) (ha : a ∈ S) : encode12 a ∈ colors.flatten := by
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_map.mpr ⟨c ⟨a,ha⟩, by simp, rfl⟩,
      List.mem_map.mpr ⟨⟨a,ha⟩, (hcls _ _).mpr rfl, rfl⟩⟩
  refine ⟨colors,?_⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [colors], ?_⟩, ?_⟩, ?_⟩
  · intro ms hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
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


private abbrev Line := Fin 17
private abbrev Side := Fin 4
private abbrev Labels := Line → Fin 5

private def profile (b : Bool) : Nat := if b then 18 else 17

private theorem outerLength (b : Bool) : (outerLines (profile b)).length = 17 := by
  cases b <;> decide +kernel

private def bare (b : Bool) (j : Line) : Nat :=
  (outerLines (profile b))[j.val]'(by rw [outerLength]; exact j.isLt)

private theorem bare_spec (b : Bool) :
    (∀ j : Line, bare b j < 4096 ∧ bare b j &&& 31 = 0 ∧
       count12 (bare b j) = if j.val < 2 then 3 else 2) ∧ Function.Injective (bare b) := by
  cases b <;> decide +kernel

private def words (b : Bool) (l : Labels) : List Nat :=
  List.ofFn fun j => attachFrame (bare b j) (l j)

private theorem outer_ofFn (b : Bool) : List.ofFn (bare b) = outerLines (profile b) := by
  apply List.ext_getElem
  · simp [outerLength]
  · intro n h h'
    rw [List.getElem_ofFn]
    rfl

private theorem words_inner (b : Bool) (label : Nat → Fin 5) :
    words b (fun j => label (bare b j)) = innerLines (profile b) label := by
  unfold words innerLines
  rw [← outer_ofFn b, List.map_ofFn]
  rfl

private theorem word_bound (b : Bool) (j : Line) (a : Fin 5) :
    attachFrame (bare b j) a < 4096 := by
  unfold attachFrame
  split
  · exact Nat.or_lt_two_pow (n := 12) ((bare_spec b).1 j).1
      (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact ((bare_spec b).1 j).1

private theorem words_bound (b : Bool) (l : Labels) : ∀ m ∈ words b l, m < 4096 := by
  intro m hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact word_bound b j (l j)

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

private def rowCode (l : Labels) (f : Side) : Nat :=
  bitsOf fun j => l j == sideLabel f

private theorem rowCode_bit (l : Labels) (f : Side) (j : Line) :
    (rowCode l f).testBit j.val = true ↔ l j = sideLabel f := by
  simp [rowCode, bitsOf_spec, j.isLt]

private theorem rowCode_bound (l : Labels) (f : Side) : rowCode l f < 131072 :=
  bitsOf_lt _

private def stateAt (b : Bool) (l : Labels) : Blocks := stateOf12 (words b l)

private theorem mem_stateAt {b : Bool} {l : Labels} {A : Block} :
    A ∈ stateAt b l ↔ ∃ j : Line, decode12 (attachFrame (bare b j) (l j)) = A := by
  simp only [stateAt, stateOf12, mem_image, List.mem_toFinset, words, List.mem_ofFn]
  constructor
  · rintro ⟨m,⟨j,rfl⟩,hm⟩
    exact ⟨j,hm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,rfl⟩

private theorem bare_test_left (b : Bool) (j : Line) (v : Nat) (hv : v < 5) :
    (bare b j).testBit v = false := by
  have h := congrArg (fun m : Nat => m.testBit v) ((bare_spec b).1 j).2.1
  rw [Nat.testBit_and, Nat.zero_testBit] at h
  have he : (31 : Nat).testBit v = true := by interval_cases v <;> decide
  simpa [he] using h

private theorem attach_outer (b : Bool) (j : Line) (a : Fin 5) :
    attachFrame (bare b j) a &&& 4064 = bare b j := by
  apply Nat.eq_of_testBit_eq
  intro v
  rw [Nat.testBit_and]
  by_cases hv : v < 5
  · have hz : (4064 : Nat).testBit v = false := by interval_cases v <;> decide
    simp [hz, bare_test_left b j v hv]
  by_cases hu : v < 12
  · have ho : (4064 : Nat).testBit v = true := by interval_cases v <;> decide
    have hne : a.val ≠ v := by have := a.isLt; omega
    by_cases ha : a.val < 4
    · simp only [attachFrame, if_pos ha, ho, Bool.and_true, Nat.testBit_or,
        Nat.testBit_two_pow, decide_eq_false hne, Bool.or_false]
    · simp only [attachFrame, if_neg ha, ho, Bool.and_true]
  · have hz : (4064 : Nat).testBit v = false := Nat.testBit_lt_two_pow
      ((by decide : 4064 < 2^12).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
    have hz' : (bare b j).testBit v = false := Nat.testBit_lt_two_pow
      (((bare_spec b).1 j).1.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
    simp [hz,hz']

private theorem attach_word_inj (b : Bool) (l : Labels) :
    Function.Injective (fun j => attachFrame (bare b j) (l j)) := by
  intro j k he
  apply (bare_spec b).2
  simpa only [attach_outer] using congrArg (fun m : Nat => m &&& 4064) he

private theorem attach_split (b : Bool) (j : Line) (a : Fin 5) :
    decode12 (attachFrame (bare b j) a) =
      if a.val < 4 then insert (a.castLE (by decide)) (decode12 (bare b j)) else decode12 (bare b j) := by
  unfold attachFrame
  split
  next ha =>
    ext x
    simp only [if_pos ha, decode12, mem_filter, mem_univ, true_and, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, mem_insert,
      Fin.ext_iff, Fin.val_castLE]
    tauto
  next ha => simp [ha]

private theorem attach_perm {b : Bool} (e : Point ≃ Point) (he : respects e)
    (p : Equiv.Perm Line) (f : Equiv.Perm (Fin 5))
    (hf : ∀ x : Fin 5, e (x.castLE (by decide)) = (f x).castLE (by decide))
    (hfixed : f 4 = 4)
    (hp : ∀ j, (decode12 (bare b j)).map e.toEmbedding = decode12 (bare b (p j)))
    (l : Labels) :
    stateAt b (fun j => f (l (p.symm j))) = (stateAt b l).image (map e.toEmbedding) := by
  have h (j : Line) : (decode12 (attachFrame (bare b j) (l j))).map e.toEmbedding =
      decode12 (attachFrame (bare b (p j)) (f (l j))) := by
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
    · rw [if_neg ha, if_neg (fun hh => ha ((hlt _).mp hh))]
      exact hp j
  ext A
  simp only [mem_stateAt, mem_image]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨p.symm j,rfl⟩,by simp only [h, p.apply_symm_apply]⟩
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨j,rfl⟩ := hB
    exact ⟨p j, by simp only [p.symm_apply_apply, h]⟩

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

private def rowPoints (b : Bool) (r : Nat) : Nat :=
  (List.ofFn fun j : Line => if r.testBit j.val then bare b j else 0).foldr (· ||| ·) 0

private theorem fold_or_bit (xs : List Nat) (v : Nat) :
    ((xs.foldr (· ||| ·) 0) : Nat).testBit v = true ↔ ∃ m ∈ xs, m.testBit v = true := by
  induction xs with
  | nil => simp
  | cons m ms ih => simp [Nat.testBit_or, Bool.or_eq_true, ih]

private theorem rowPoints_bit (b : Bool) (r v : Nat) :
    (rowPoints b r).testBit v = true ↔
      ∃ j : Line, r.testBit j.val = true ∧ (bare b j).testBit v = true := by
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

private def tags (b : Bool) (t : Template) (l : Labels) : List Tag :=
  staticTags t ++ List.ofFn fun j : Line =>
    (attachFrame (bare b j) (l j),pickColor t.colors j.val)

private def coneLabel : Labels := fun _ => 4

private def colorAtSide (b : Bool) (t : Template) (f : Side) (r : Nat) : Bool :=
  decide ((((staticTags t).filter fun p => p.1.testBit f.val).map Prod.snd ++
    ((List.finRange 17).filter (fun j => r.testBit j.val)).map
      (fun j => pickColor t.colors j.val)).Nodup)

private theorem attach_sidebit (b : Bool) (j : Line) (l : Fin 5) (f : Side) :
    (attachFrame (bare b j) l).testBit f.val = (l == sideLabel f) := by
  have hf := f.isLt
  have h : l.val = f.val ↔ l = sideLabel f := by simp [sideLabel, Fin.ext_iff]
  by_cases hl : l.val < 4
  · rw [attachFrame, if_pos hl, Nat.testBit_or, bare_test_left b j f.val (by omega),
      Bool.false_or, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, beq_iff_eq] using h
  · have hn : l ≠ sideLabel f := fun he => hl (by simpa [sideLabel,he] using hf)
    simp [attachFrame, hl, bare_test_left b j f.val (by omega), hn]

private theorem attach_otherbit (b : Bool) (j : Line) (l : Fin 5) (v : Nat)
    (h : 4 ≤ v) : (attachFrame (bare b j) l).testBit v = (bare b j).testBit v := by
  by_cases ht : l.val < 4
  · simp [attachFrame, ht, Nat.testBit_or, Nat.testBit_two_pow, show l.val ≠ v by omega]
  · simp [attachFrame,ht]

private theorem uniqueAt_side (b : Bool) (l : Labels) (t : Template) (f : Side) :
    uniqueAt (tags b t l) f.val = colorAtSide b t f (rowCode l f) := by
  simp only [uniqueAt, colorAtSide, tags, List.filter_append, List.map_append]
  have ofFn_map (g : Line → Tag) : List.ofFn g = (List.finRange 17).map g := by
    rw [List.finRange, List.map_ofFn]
    rfl
  have h :
      ((List.ofFn fun j : Line => (attachFrame (bare b j) (l j),pickColor t.colors j.val)).filter
        (fun p => p.1.testBit f.val)).map Prod.snd =
      ((List.finRange 17).filter (fun j => (rowCode l f).testBit j.val)).map
        (fun j => pickColor t.colors j.val) := by
    rw [ofFn_map, List.filter_map, List.map_map]
    congr 2
    funext j
    simp only [Function.comp_apply, attach_sidebit, rowCode, bitsOf_spec, dif_pos j.isLt]
  rw [h]

private theorem uniqueAt_fixed (b : Bool) (l : Labels) (t : Template) (v : Nat) (hv : 4 ≤ v) :
    uniqueAt (tags b t l) v = uniqueAt (tags b t coneLabel) v := by
  simp only [uniqueAt, tags, List.filter_append, List.map_append]
  let A (k : Labels) (j : Line) := (attachFrame (bare b j) (k j),pickColor t.colors j.val)
  have h (k : Labels) :
      ((List.ofFn (A k)).filter (fun t => t.1.testBit v)).map Prod.snd =
        ((List.finRange 17).filter (fun j => (bare b j).testBit v)).map
          (fun j => pickColor t.colors j.val) := by
    have he : List.ofFn (A k) = (List.finRange 17).map (A k) := by
      rw [List.finRange, List.map_ofFn]
      rfl
    rw [he, List.filter_map, List.map_map]
    congr 1
    apply congrArg (fun p : Line → Bool => (List.finRange 17).filter p)
    funext j
    exact attach_otherbit b j (k j) v hv
  rw [h l, h coneLabel]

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

private theorem tags_bound (b : Bool) (t : Template) (l : Labels) :
    ∀ tag ∈ tags b t l, tag.1 < 4096 := by
  intro tag htag
  rcases List.mem_append.mp htag with h | h
  · rcases List.mem_append.mp h with h | h
    · have H : ∀ tag ∈ baseTags, tag.1 < 4096 := by decide +kernel
      exact H tag h
    · obtain ⟨x,y,e⟩ := extraTag_shape t tag h
      rw [e]
      exact crossAt_bound x y
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact word_bound b j (l j)

private def missLeft (t : Template) (x : Left) (p : Nat) : List Right :=
  (List.finRange 7).filter (fun y => !(edgeAt t x y || p.testBit (y.val + 5)))

private def allPoints (ps : List Nat) : Nat := ps.foldr (· ||| ·) 0

private def coneOK (b : Bool) (t : Template) : Bool :=
  (List.range 12).all (uniqueAt (tags b t coneLabel)) && (missLeft t 4 0).length ≤ 4

private def sideOK (b : Bool) (t : Template) (f : Side) (r : Nat) : Bool :=
  colorAtSide b t f r && (missLeft t (sideLabel f) (rowPoints b r)).length ≤ 4

private def attend (t : Template) (y : Right) : Bool :=
  (List.finRange 5).any (fun x => edgeAt t x y)

private def rightOK (t : Template) (p : Nat) : Bool :=
  (List.finRange 7).all fun y => p.testBit (y.val + 5) || attend t y

private theorem no_missing_tag (b : Bool) (t : Template) (l : Labels) (x : Left) (y : Right)
    (h : edgeAt t x y = true) : crossAt x y ∉ missing (Row.mk (words b l) (render (tags b t l))) := by
  intro hm
  obtain ⟨c,hc⟩ := tagged_edge t x y h
  have htag : (crossAt x y,c) ∈ tags b t l :=
    List.mem_append_left _ (List.mem_append_right _ hc)
  have hs := List.contains_iff_mem.mpr ((render_member _ _).mpr ⟨_,htag⟩)
  have hc := (List.mem_filter.mp hm).2
  rw [hs] at hc
  simp at hc

private theorem no_missing_row (b : Bool) (l : Labels) (cs : List (List Nat)) (f : Side) (y : Right)
    (hp : (rowPoints b (rowCode l f)).testBit (y.val + 5) = true) :
    crossAt (sideLabel f) y ∉ missing (Row.mk (words b l) cs) := by
  intro hm
  obtain ⟨j,hr,hp⟩ := (rowPoints_bit b _ _).mp hp
  have hlabel := (rowCode_bit l f j).mp hr
  let m := attachFrame (bare b j) (l j)
  have hf : m.testBit f.val = true := by simp [m, attach_sidebit, hlabel]
  have hy : m.testBit (y.val + 5) = true := by rwa [attach_otherbit b j _ _ (by omega)] 
  have he : m &&& crossAt (sideLabel f) y = crossAt (sideLabel f) y := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and]
    by_cases hv : (crossAt (sideLabel f) y).testBit v = true
    · rcases (crossAt_bit _ _ _).mp hv with he | he
      · change f.val = v at he
        subst v
        simp [hf,hv]
      · subst v
        simp [hy,hv]
    · simp [Bool.eq_false_iff.mpr hv]
  have hfree := ((List.mem_filter.mp hm).2)
  have hfree' := (Bool.and_eq_true_iff.mp hfree).1
  have hn := List.all_eq_true.mp hfree' m (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact (bne_iff_ne.mp hn) he

private def rowsPointUnion (b : Bool) (l : Labels) : Nat :=
  allPoints (List.ofFn fun f : Side => rowPoints b (rowCode l f))

private theorem template_sound (b : Bool) (t : Template) (l : Labels)
    (hc : coneOK b t = true)
    (hs : ∀ f : Side, sideOK b t f (rowCode l f) = true)
    (hr : rightOK t (rowsPointUnion b l) = true) :
    ∃ cs, checkColors (words b l) cs = true := by
  let ts := tags b t l
  let cs := render ts
  rcases Bool.and_eq_true_iff.mp hc with ⟨huniq,hcone⟩
  have hleft (f : Side) := Bool.and_eq_true_iff.mp (hs f)
  refine ⟨cs, ?_⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [cs,render], ?_⟩,?_⟩,?_⟩
  · exact List.all_eq_true.mp (render_disjoint ts (tags_bound b t l) (fun v hv => by
      by_cases h : v < 4
      · rw [← show (⟨v,h⟩ : Side).val = v from rfl, uniqueAt_side]
        exact (hleft ⟨v,h⟩).1
      · have hv4 : 4 ≤ v := by omega
        rw [uniqueAt_fixed b l t v hv4]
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
    let ms := (missing (Row.mk (words b l) cs)).filter (fun m => m.testBit v)
    have nd : ms.Nodup := (crossMasks_nodup.filter _).filter _
    have get (m : Nat) (h : m ∈ ms) :
        ∃ x : Left, ∃ y : Right, m = crossAt x y ∧
          (x.val = v ∨ y.val + 5 = v) ∧ m ∈ missing (Row.mk (words b l) cs) := by
      have hm := List.mem_filter.mp h
      have hh := (List.mem_filter.mp hm.1).1
      rw [crossMasks_list] at hh
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hh
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨x,y,rfl,(crossAt_bit _ _ _).mp hm.2,hm.1⟩
    have leftBound (x : Left) (hx : x.val = v) (p : Nat)
        (hp : ∀ y : Right, p.testBit (y.val + 5) = true →
          crossAt x y ∉ missing (Row.mk (words b l) cs))
        (hn : (missLeft t x p).length ≤ 4) : ms.length ≤ 4 := by
      have sub : ms.toFinset ⊆ ((missLeft t x p).map (crossAt x)).toFinset := by
        intro m hm
        obtain ⟨u,y,rfl,he,hms⟩ := get m (List.mem_toFinset.mp hm)
        have hux : u = x := Fin.ext ((he.resolve_right (by have := x.isLt; omega)).trans hx.symm)
        subst u
        apply List.mem_toFinset.mpr
        refine List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩
        have h₁ := Bool.eq_false_iff.mpr (fun h => no_missing_tag b t l x y h hms)
        have h₂ := Bool.eq_false_iff.mpr (fun h => hp y h hms)
        simp [h₁,h₂]
      rw [← List.toFinset_card_of_nodup nd]
      exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (by simpa using hn))
    by_cases hv5 : v < 5
    · by_cases hv4 : v < 4
      · let f : Side := ⟨v,hv4⟩
        exact leftBound (sideLabel f) rfl _ (no_missing_row b l cs f) (of_decide_eq_true (hleft f).2)
      · have h : v = 4 := by omega
        exact leftBound 4 h.symm 0 (by simp) (of_decide_eq_true hcone)
    · let y : Right := ⟨v-5,by have := List.mem_range.mp hv; omega⟩
      have hy : y.val + 5 = v := by dsimp [y]; omega
      have covered : ∃ x : Left, crossAt x y ∉ missing (Row.mk (words b l) cs) := by
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hr y (by simp)) with h | h
        · obtain ⟨p,hp,hbit⟩ := (fold_or_bit _ _).mp h
          obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
          exact ⟨sideLabel f,no_missing_row b l cs f y hbit⟩
        · obtain ⟨x,_,hx⟩ := List.any_eq_true.mp h
          exact ⟨x,no_missing_tag b t l x y hx⟩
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

private theorem relabel_trans (b : Bool) (l l' l'' : Labels)
    (e f : Point ≃ Point)
    (h : stateAt b l' = (stateAt b l).image (map e.toEmbedding))
    (h' : stateAt b l'' = (stateAt b l').image (map f.toEmbedding)) :
    stateAt b l'' = (stateAt b l).image (map (e.trans f).toEmbedding) := by
  rw [h',h,image_image]
  exact congrArg (fun g => (stateAt b l).image g) (funext (map_twice e f))

private theorem cast_side_inj : Function.Injective sideLabel := by
  intro a b h
  exact Fin.ext (congrArg (Fin.val : Fin 5 → Nat) h)

private def swapRows (a b : Side) (l : Labels) : Labels :=
  fun j => Equiv.swap (sideLabel a) (sideLabel b) (l j)

private theorem swap_rel (b : Bool) (a c : Side) (l : Labels) :
    ∃ e : Point ≃ Point, respects e ∧
      stateAt b (swapRows a c l) = (stateAt b l).image (map e.toEmbedding) := by
  let f := Equiv.swap (sideLabel a) (sideLabel c)
  have h4 : f 4 = 4 := Equiv.swap_apply_of_ne_of_ne
    (by have := a.isLt; simp [sideLabel,Fin.ext_iff]; omega)
    (by have := c.isLt; simp [sideLabel,Fin.ext_iff]; omega)
  refine ⟨framePerm f,framePerm_respects f h4,?_⟩
  apply attach_perm (framePerm f) (framePerm_respects f h4) (Equiv.refl Line) f
  · intro x
    simp [framePerm, x.isLt]
  · exact h4
  · intro j
    have hfix (x : Point) (hx : x ∈ decode12 (bare b j)) : framePerm f x = x := by
      have ht := (mem_filter.mp hx).2
      by_cases h : x.val < 5
      · rw [bare_test_left b j _ h] at ht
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

private theorem swap_code (a b f : Side) (l : Labels) :
    rowCode (swapRows a b l) f = rowCode l (Equiv.swap a b f) := by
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

private def linePos (w i : Nat) : Nat := (w >>> (5*i)) &&& 31

private def checkAction (b : Bool) (w q : Nat) : Bool :=
  checkPerm w &&
  (List.range 5).all (fun x => pos w x == x) &&
  ((List.range 17).map (linePos q)).all (fun j => j < 17) &&
  decide (((List.range 17).map (linePos q)).Nodup) &&
  (List.finRange 17).all (fun j => moveMask w (bare b j) == bare b (Fin.ofNat 17 (linePos q j.val)))

private def moveCode (q r : Nat) : Nat :=
  ((r.bitIndices.filter (fun i => i < 17)).map (fun i => 2^linePos q i)).foldr (· ||| ·) 0

private theorem moveCode_bit (q r v : Nat) :
    (moveCode q r).testBit v = true ↔
      ∃ j : Line, r.testBit j.val = true ∧ linePos q j.val = v := by
  unfold moveCode
  rw [fold_or_bit]
  constructor
  · rintro ⟨m,hm,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hr,hi'⟩ := List.mem_filter.mp hi
    exact ⟨⟨i,of_decide_eq_true hi'⟩,Nat.mem_bitIndices.mp hr,by
      simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hv⟩
  · rintro ⟨i,hr,he⟩
    refine ⟨_,List.mem_map.mpr ⟨i.val,List.mem_filter.mpr ⟨Nat.mem_bitIndices.mpr hr,decide_eq_true i.isLt⟩,rfl⟩,?_⟩
    simp [Nat.testBit_two_pow,he]

private theorem outer_rel {b : Bool} {w q : Nat} (h : checkAction b w q = true) (l : Labels) :
    ∃ (l' : Labels) (e : Point ≃ Point), respects e ∧
      stateAt b l' = (stateAt b l).image (map e.toEmbedding) ∧
      ∀ f : Side, rowCode l' f = moveCode q (rowCode l f) := by
  simp only [checkAction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hw,hfix⟩,hb⟩,hn⟩,hmove⟩ := h
  obtain ⟨e,he,hev⟩ := perm_of_check hw
  let F : Line → Line := fun j =>
    ⟨linePos q j.val, hb _ (List.mem_map_of_mem (List.mem_range.mpr j.isLt))⟩
  have hF : Function.Injective F := by
    intro j k hh
    exact Fin.ext ((List.inj_on_of_nodup_map hn) (List.mem_range.mpr j.isLt)
      (List.mem_range.mpr k.isLt) (congrArg Fin.val hh))
  let p : Equiv.Perm Line := Equiv.ofBijective F ⟨hF,Finite.injective_iff_surjective.mp hF⟩
  have hp (j : Line) : (p j).val = linePos q j.val := rfl
  let l' : Labels := fun j => l (p.symm j)
  refine ⟨l',e,he,?_,?_⟩
  · apply attach_perm e he p (Equiv.refl (Fin 5)) _ rfl _ l
    · intro x
      apply Fin.ext
      rw [hev]
      exact hfix x.val (List.mem_range.mpr x.isLt)
    · intro j
      rw [← moveMask_decode hev]
      have hm := hmove j (by simp)
      rw [hm]
      congr 2
      apply Fin.ext
      simp [Fin.ofNat, ← hp j, Nat.mod_eq_of_lt (p j).isLt]
  · intro f
    apply Nat.eq_of_testBit_eq
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [moveCode_bit]
    by_cases hv : v < 17
    · let j : Line := ⟨v,hv⟩
      change (rowCode l' f).testBit j.val = true ↔ _
      rw [rowCode_bit]
      constructor
      · intro hj
        exact ⟨p.symm j,(rowCode_bit _ _ _).mpr hj,by rw [← hp,p.apply_symm_apply]⟩
      · rintro ⟨k,hk,hv'⟩
        have heq : p k = j := Fin.ext ((hp k).trans hv')
        rw [← heq]
        simpa [l'] using (rowCode_bit _ _ _).mp hk
    · have hz := Nat.testBit_lt_two_pow
        ((rowCode_bound l' f).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 17 ≤ v)))
      rw [hz]
      constructor
      · intro hn
        cases hn
      · rintro ⟨k,_,hk⟩
        have hlt := (p k).isLt
        rw [hp k, hk] at hlt
        omega

private def rankRows (r : Side → Nat) : Nat :=
  2251799813685248 * r 0 + 17179869184 * r 1 + 131072 * r 2 + r 3

private theorem rank_lt {r s : Side → Nat} (hr : ∀ f, r f < 131072) (hs : ∀ f, s f < 131072)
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

private def Rel (b : Bool) (l l' : Labels) : Prop :=
  ∃ e : Point ≃ Point, respects e ∧ stateAt b l' = (stateAt b l).image (map e.toEmbedding)

private def Maximal (b : Bool) (l : Labels) : Prop :=
  ∀ k : Labels, Rel b l k → rankRows (rowCode k) ≤ rankRows (rowCode l)

private theorem state_refl (S : Blocks) :
    S = S.image (map (Equiv.refl Point).toEmbedding) := by
  have h : (map (Equiv.refl Point).toEmbedding : Block → Block) = id :=
    funext fun A => Finset.map_refl
  rw [h,image_id]

private theorem max_relabel (b : Bool) (l : Labels) :
    ∃ k : Labels, Rel b l k ∧ Maximal b k := by
  classical
  let S : Set Labels := {k | Rel b l k}
  have hS : l ∈ S := by
    exact ⟨Equiv.refl _,respects_refl,state_refl (stateAt b l)⟩
  obtain ⟨k,hk,hmax⟩ := Set.exists_max_image S (fun x => rankRows (rowCode x))
    (Set.toFinite S) ⟨l,hS⟩
  have hr : Rel b l k := hk
  refine ⟨k,hr,fun u hu => hmax u ?_⟩
  obtain ⟨e,he,hs⟩ := hr
  obtain ⟨f,hf,hs'⟩ := hu
  exact ⟨e.trans f,respects_trans he hf,relabel_trans b _ _ _ e f hs hs'⟩

private theorem rows_sorted {b : Bool} {l : Labels} (h : Maximal b l) (a c : Side)
    (hac : a.val < c.val) : rowCode l c ≤ rowCode l a := by
  by_contra! hn
  apply (not_lt_of_ge (h (swapRows a c l) (swap_rel b a c l)))
  apply rank_lt (rowCode_bound _) (rowCode_bound _) a
  · intro f hf
    rw [swap_code,Equiv.swap_apply_of_ne_of_ne (by
      intro he; subst f; omega) (by intro he; subst f; omega)]
  · simpa only [swap_code, Equiv.swap_apply_left] using hn

private theorem rows_canonical {b : Bool} {l : Labels} (h : Maximal b l)
    (w q : Nat) (hq : checkAction b w q = true) (f : Side)
    (hp : ∀ g : Side, g.val < f.val → moveCode q (rowCode l g) = rowCode l g) :
    moveCode q (rowCode l f) ≤ rowCode l f := by
  obtain ⟨k,e,he,hr,hcode⟩ := outer_rel hq l
  by_contra! hn
  apply (not_lt_of_ge (h k ⟨e,he,hr⟩))
  apply rank_lt (rowCode_bound _) (rowCode_bound _) f
  · intro g hg
    rw [hcode,hp g hg]
  · rwa [hcode]

private theorem rows_upper {b : Bool} {l : Labels} (h : Maximal b l)
    (w q : Nat) (hq : checkAction b w q = true) (f : Side) :
    moveCode q (rowCode l f) ≤ rowCode l 0 := by
  obtain ⟨k,e,he,hr,hcode⟩ := outer_rel hq l
  obtain ⟨e',he',hr'⟩ := swap_rel b f 0 k
  by_contra! hn
  apply (not_lt_of_ge (h (swapRows f 0 k) ⟨e.trans e',respects_trans he he',
    relabel_trans b l k _ e e' hr hr'⟩))
  apply rank_lt (rowCode_bound _) (rowCode_bound _) (0 : Side)
  · intro g hg
    exact False.elim (Nat.not_lt_zero _ hg)
  · rwa [swap_code,Equiv.swap_apply_right,hcode]

private def matchingRows : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m :: ms => (matchingRows ms).flatMap fun (r,p) =>
      (Nat.bit false r,p) ::
        if m &&& p == 0 then [(Nat.bit true r,m ||| p)] else []

private theorem choose_matching {n : Nat} (m : Fin n → Nat) (f : Fin n → Bool)
    (h : ∀ j k, j ≠ k → f j = true → f k = true → m j &&& m k = 0) :
    (bitsOf f, allPoints (List.ofFn fun j => if f j then m j else 0)) ∈
      matchingRows (List.ofFn m) := by
  induction n with
  | zero => simp [bitsOf,allPoints,matchingRows]
  | succ n ih =>
    let m' : Fin n → Nat := fun j => m j.succ
    let f' : Fin n → Bool := fun j => f j.succ
    let p := allPoints (List.ofFn fun j => if f' j then m' j else 0)
    have hi : (bitsOf f',p) ∈ matchingRows (List.ofFn m') :=
      ih m' f' fun j k hne => h j.succ k.succ (fun he => hne (Fin.succ_injective _ he))
    rw [List.ofFn_succ]
    unfold matchingRows
    apply List.mem_flatMap.mpr
    refine ⟨(bitsOf f',p),hi,?_⟩
    have hb : bitsOf f = Nat.bit (f 0) (bitsOf f') := by simp [bitsOf,List.ofFn_succ,f']
    have hp : allPoints (List.ofFn fun j => if f j then m j else 0) =
        (if f 0 then m 0 else 0) ||| p := by simp only [List.ofFn_succ,allPoints,List.foldr_cons,p,f',m']
    rw [hb,hp]
    by_cases h0 : f 0 = true
    · have hz : m 0 &&& p = 0 := by
        apply Nat.eq_of_testBit_eq
        intro v
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hv : p.testBit v = true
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

private theorem attach_outerbit (b : Bool) (j : Line) (a : Fin 5) (x : Point) (hx : x ∈ outer) :
    x ∈ decode12 (attachFrame (bare b j) a) ↔ x ∈ decode12 (bare b j) := by
  have hx5 : 5 ≤ x.val := (mem_filter.mp hx).2
  simp only [decode12,mem_filter,mem_univ,true_and]
  rw [attach_otherbit _ _ _ _ (by omega)]

private theorem rows_match {b : Bool} {l : Labels} (h : Valid (words b l)) (f : Side) :
    (rowCode l f, rowPoints b (rowCode l f)) ∈ matchingRows (outerLines (profile b)) := by
  rw [← outer_ofFn b]
  have hp : rowPoints b (rowCode l f) =
      allPoints (List.ofFn fun j : Line => if l j == sideLabel f then bare b j else 0) := by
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
  have hab : (bare b j).testBit v = true ∧ (bare b k).testBit v = true :=
    Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false he)
  have hv5 : 5 ≤ v := by
    by_contra! hv
    rw [bare_test_left b j v hv] at hab
    cases hab.1
  have hv12 : v < 12 := by
    by_contra! hv
    have hz := Nat.testBit_lt_two_pow (((bare_spec b).1 j).1.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hv))
    rw [hz] at hab
    cases hab.1
  let x : Point := ⟨v,hv12⟩
  have hx : x ∈ outer := mem_filter.mpr ⟨mem_univ _,hv5⟩
  let A := decode12 (attachFrame (bare b j) (l j))
  let B := decode12 (attachFrame (bare b k) (l k))
  have hm : A ∈ stateAt b l := mem_stateAt.mpr ⟨j,rfl⟩
  have hn : B ∈ stateAt b l := mem_stateAt.mpr ⟨k,rfl⟩
  have hAB : A ≠ B := fun he => hne (attach_word_inj b l
    (by simpa only [encode12_decode12 (word_bound b j (l j)),
      encode12_decode12 (word_bound b k (l k))] using (show encode12 (decode12 (attachFrame (bare b j) (l j))) =
      encode12 (decode12 (attachFrame (bare b k) (l k))) from congrArg encode12 he)))
  have H := (space_of_valid (words_bound b l) h).2.1 A hm B hn hAB
  have hfM : sidePoint f ∈ A ∩ B := by
    apply mem_inter.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,(attach_sidebit b j (l j) f).trans hj⟩,
      mem_filter.mpr ⟨mem_univ _,(attach_sidebit b k (l k) f).trans hk⟩⟩
  have hxM : x ∈ A ∩ B := by
    apply mem_inter.mpr
    exact ⟨(attach_outerbit b j (l j) x hx).mpr (mem_filter.mpr ⟨mem_univ _,hab.1⟩),
      (attach_outerbit b k (l k) x hx).mpr (mem_filter.mpr ⟨mem_univ _,hab.2⟩)⟩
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

private theorem rows_separate (l : Labels) (x y : Side) (h : x ≠ y) :
    rowCode l x &&& rowCode l y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hj : j < 17
  · change _ = false
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    exact h (cast_side_inj (((rowCode_bit l x ⟨j,hj⟩).mp ha).symm.trans
      ((rowCode_bit l y ⟨j,hj⟩).mp hb)))
  · have hz : (rowCode l x).testBit j = false := Nat.testBit_lt_two_pow
      ((rowCode_bound l x).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 17 ≤ j)))
    simp [hz]

private def triplePoints (b : Bool) : Nat := bare b 0 ||| bare b 1

private theorem support_rows {b : Bool} {l : Labels} (hv : Valid (words b l)) :
    triplePoints b ||| rowsPointUnion b l = 4064 := by
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases hv5 : v < 5
  · have ha : (4064 : Nat).testBit v = false := by interval_cases v <;> decide
    have hb : (rowsPointUnion b l).testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨p,hp,ht⟩ := (fold_or_bit _ _).mp he
      obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨j,_,hbit⟩ := (rowPoints_bit b _ _).mp ht
      rw [bare_test_left b j v hv5] at hbit
      cases hbit
    simp [ha, hb, triplePoints, Nat.testBit_or, bare_test_left b _ v hv5]
  · by_cases hv12 : v < 12
    · have ht : (4064 : Nat).testBit v = true := by interval_cases v <;> decide
      rw [ht,Nat.testBit_or,Bool.or_eq_true]
      obtain ⟨m,hm,hvbit⟩ := hv.2.2.2.2.1 v
        (List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
      obtain ⟨hm',hs⟩ := mem_filter.mp hm
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm')
      rw [attach_otherbit _ _ _ _ (by omega)] at hvbit
      by_cases hj : j.val < 2
      · left
        have he : j = 0 ∨ j = 1 := by
          have : j.val = 0 ∨ j.val = 1 := by omega
          exact this.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
        rcases he with rfl | rfl
        · simp only [triplePoints, Nat.testBit_or, hvbit, Bool.true_or]
        · simp only [triplePoints, Nat.testBit_or, hvbit, Bool.or_true]
      · right
        have hl : (l j).val < 4 := by
          by_contra hn
          simp only [attachFrame, if_neg hn, (bare_spec b).1 j |>.2.2, if_neg hj] at hs
          omega
        let f : Side := ⟨(l j).val,hl⟩
        have hr := (rowCode_bit l f j).mpr (Fin.ext rfl)
        exact (fold_or_bit _ _).mpr
          ⟨_,List.mem_ofFn.mpr ⟨f,rfl⟩,(rowPoints_bit b _ _).mpr ⟨j,hr,hvbit⟩⟩
    · have upper (m : Nat) (hm : m < 4096) : m.testBit v = false :=
        Nat.testBit_lt_two_pow (hm.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 12 ≤ v)))
      have hb : (rowsPointUnion b l).testBit v = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨p,hp,ht⟩ := (fold_or_bit _ _).mp he
        obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨j,_,hbit⟩ := (rowPoints_bit b _ _).mp ht
        rw [upper _ ((bare_spec b).1 j).1] at hbit
        cases hbit
      simp [triplePoints,Nat.testBit_or,hb, upper _ ((bare_spec b).1 _).1,
        upper 4064 (by decide)]

private def blockedColors (t : Template) (f : Side) : List (Fin 8) :=
  ((staticTags t).filter fun p => p.1.testBit f.val).map Prod.snd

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
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [Nat.testBit_two_pow]⟩

private def fastSide (t : Template) (f : Side) (r p : Nat) : Bool :=
  let cs := r.bitIndices.map (pickColor t.colors)
  decide cs.Nodup &&
    cs.all (fun c => !t.bans.testBit (8*f.val+c.val)) &&
    (missLeft t (sideLabel f) p).length ≤ 4

private theorem fastSide_sound {b : Bool} {t : Template} {f : Side} {r : Nat}
    (hc : coneOK b t = true) (hb : checkedBans t = true)
    (h : fastSide t f r (rowPoints b r) = true) : sideOK b t f r = true := by
  simp only [fastSide,Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd,hd⟩,hl⟩ := h
  refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true hl⟩
  apply decide_eq_true
  apply List.nodup_append'.mpr
  let js := (List.finRange 17).filter (fun j : Line => r.testBit j.val)
  have memBits (j : Line) (hj : j ∈ js) : j.val ∈ r.bitIndices :=
    Nat.mem_bitIndices.mpr ((List.mem_filter.mp hj).2)
  have h0 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 f.val
    (List.mem_range.mpr (by have := f.isLt; omega))
  have h1 := of_decide_eq_true h0
  simp only [uniqueAt, tags, List.filter_append, List.map_append] at h1
  refine ⟨(List.nodup_append'.mp h1).1, ?_, ?_⟩
  · exact ((List.nodup_finRange 17).filter _).map_on (fun j hj k hk e =>
      Fin.ext (List.inj_on_of_nodup_map hnd (memBits j hj) (memBits k hk) e))
  · intro c hf hc'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc'
    have he := bans_correct hb f (pickColor t.colors j.val)
    have hav := List.all_eq_true.mp hd (pickColor t.colors j.val)
      (List.mem_map.mpr ⟨j.val,memBits j hj,rfl⟩)
    have hh : (blockedColors t f).contains (pickColor t.colors j.val) = true := List.contains_iff_mem.mpr hf
    rw [he,hh] at hav
    cases hav

private def spreadTag (p : Tag) : Nat := p.1 <<< (12*p.2.val)

private def fastCone (b : Bool) (t : Template) : Bool :=
  pairwiseDisjoint ((tags b t coneLabel).map spreadTag) 0 &&
    (missLeft t 4 0).length ≤ 4

private theorem spread_bit (p : Tag) (v : Nat) (hv : p.1.testBit v = true) :
    (spreadTag p).testBit (12*p.2.val+v) = true := by
  rw [spreadTag,Nat.testBit_shiftLeft]
  simp [Nat.add_sub_cancel_left,hv,show 12*p.2.val ≤ 12*p.2.val+v by omega]

private theorem fastCone_sound {b : Bool} {t : Template} (h : fastCone b t = true) :
    coneOK b t = true := by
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

private def maskList {A : Type} (xs : List A) (p : A → Bool) : Nat :=
  (xs.map p).foldr Nat.bit 0

private theorem maskList_bit {A : Type} (xs : List A) (p : A → Bool) (i : Nat) :
    (maskList xs p).testBit i = xs[i]?.any p := by
  induction xs generalizing i with
  | nil => simp [maskList]
  | cons a xs ih =>
    cases i with
    | zero => simp [maskList,Nat.testBit_bit_zero]
    | succ i => simpa [maskList,Nat.testBit_bit_succ] using ih i

private inductive Packs where
  | leaf (width w : Nat)
  | branch (n : Nat) (l r : Packs)

private def unpackBans (n : Nat) : Nat :=
  (List.range 4).foldr (fun f acc =>
    let x := (n >>> (6*f)) &&& 63
    let lo := ((x &&& (2^f-1)) <<< 1)
    let hi := ((x >>> f) <<< (f+2))
    let y := lo ||| hi ||| 1 ||| (1 <<< (f+1))
    (y <<< (8*f)) ||| acc) 0

private def unpackTemplate (n : Nat) : Template :=
  ⟨n &&& 34359738367, (n >>> 35) &&& 2251799813685247,
    n >>> 110, unpackBans (n >>> 86)⟩

private def Packs.get (xs : Packs) (i : Nat) : Template :=
  match xs with
  | .leaf width w => unpackTemplate ((w >>> (width*i)) &&& (2^width-1))
  | .branch n l r => if i < n then l.get i else r.get (i-n)

private structure RowInfo where
  code : Nat
  points : Nat
  upper : Nat
  bad : Nat
  fixed : Nat
  masks : Nat × Nat × Nat × Nat

private def RowInfo.forSide (r : RowInfo) (f : Side) : Nat :=
  if f.val = 0 then r.masks.1 else if f.val = 1 then r.masks.2.1
    else if f.val = 2 then r.masks.2.2.1 else r.masks.2.2.2

private abbrev Action := Nat × Nat

private structure Data where
  actions : List Action
  rs : List RowInfo
  pcs : Packs
  num : Nat
  rightMasks : Array Nat

private def rowMeta (b : Bool) (d : Data) (r : RowInfo) : Bool :=
  (r.points == rowPoints b r.code) &&
  (r.upper == (d.actions.map (fun a => moveCode a.2 r.code)).foldl max r.code) &&
  (r.bad == maskList d.actions (fun a => r.code < moveCode a.2 r.code)) &&
  (r.fixed == maskList d.actions (fun a => moveCode a.2 r.code == r.code))

private def rowsCover (b : Bool) (d : Data) : Bool :=
  (matchingRows (outerLines (profile b))).all fun rp =>
    d.rs.any fun r => r.code == rp.1 && r.points == rp.2

private abbrev SortedRows (d : Data) :=
  d.rs.Pairwise (fun r s => r.code ≤ s.code)

private def shapeOK (b : Bool) (d : Data) : Bool :=
  (d.actions.all (fun a => checkAction b a.1 a.2)) &&
  rowsCover b d &&
  d.rs.all (rowMeta b d)

private def seedValid (b : Bool) (d : Data) (start len : Nat) : Bool :=
  (List.range' start len).all fun i => let t := d.pcs.get i
    fastCone b t && checkedBans t

private def scanMask (check : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, n, offset => if n.testBit 0 then check offset else true
  | depth+1, n, offset =>
    if n == 0 then true else
      let chunk := 2^depth
      scanMask check depth (n &&& (2^chunk-1)) offset &&
      scanMask check depth (n >>> chunk) (offset+chunk)

private theorem ones_bit (n i : Nat) (h : i < n) :
    (2^n-1).testBit i = true := by
  exact (Nat.testBit_two_pow_sub_one n i).trans (decide_eq_true h)

private theorem scan_sound (check : Nat → Bool) (depth n offset i : Nat)
    (h : scanMask check depth n offset = true)
    (hi : i < 2^depth) (hb : n.testBit i = true) :
    check (offset+i) = true := by
  induction depth generalizing n offset i with
  | zero =>
    have h0 : i = 0 := by simp at hi; omega
    subst i
    simpa [scanMask,hb] using h
  | succ depth ih =>
    have hn : n ≠ 0 := by intro he; subst n; simp at hb
    simp only [scanMask,beq_iff_eq,if_neg hn,Bool.and_eq_true] at h
    by_cases hi' : i < 2^depth
    · exact ih _ _ _ h.1 hi' (by rw [Nat.testBit_and,hb,ones_bit _ _ hi']; rfl)
    · have hge : 2^depth ≤ i := Nat.le_of_not_gt hi'
      have hlt : i - 2^depth < 2^depth := by
        rw [pow_succ] at hi
        omega
      have hshift : (n >>> (2^depth)).testBit (i-2^depth) = true := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
        exact hb
      have H := ih _ _ _ h.2 hlt hshift
      rwa [Nat.add_assoc,Nat.add_sub_of_le hge] at H
private def maskValid (d : Data) (n : Nat) (f : Template → Bool) : Bool :=
  n < 2^4096 && scanMask (fun i => i < d.num && f (d.pcs.get i)) 12 n 0

private def rowValid (d : Data) (r : RowInfo) : Bool :=
  (List.finRange 4).all fun f =>
    maskValid d (r.forSide f) (fun t => fastSide t f r.code r.points)

private def rightValid (d : Data) : Bool :=
  (List.finRange 7).all fun y =>
    maskValid d (d.rightMasks[y.val]?.getD 0) (fun t => attend t y)

private def rightChoice (d : Data) (p : Nat) (mask : Nat) : Nat :=
  ((4064 ^^^ p) &&& 4064).bitIndices.foldl
    (fun a y => a &&& (d.rightMasks[y-5]?.getD 0)) mask

private def rowPass (r : RowInfo) (last top used active : Nat) : Bool :=
  r.code ≤ last && r.upper ≤ top && (r.code &&& used == 0) && (r.bad &&& active == 0)

private def boundedAll (cap : Nat) (p : RowInfo → Bool) : List RowInfo → Bool
  | [] => true
  | r :: rs => if r.code ≤ cap then p r && boundedAll cap p rs else true

private theorem boundedAll_sound (cap : Nat) (p : RowInfo → Bool) (rs : List RowInfo)
    (h : rs.Pairwise (fun r s => r.code ≤ s.code)) (ha : boundedAll cap p rs = true)
    (r : RowInfo) (hr : r ∈ rs) (hb : r.code ≤ cap) : p r = true := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    have hp := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hr with rfl | hm
    · exact (Bool.and_eq_true_iff.mp (by simpa only [boundedAll,if_pos hb] using ha)).1
    · have hs : s.code ≤ cap := (hp.1 r hm).trans hb
      have h₂ : p s = true ∧ boundedAll cap p rs = true := by
        simpa only [boundedAll,if_pos hs,Bool.and_eq_true] using ha
      exact ih hp.2 h₂.2 hm

private def step3 (b : Bool) (d : Data) (r0 r1 r2 : RowInfo) : Bool :=
  let s := r0.code ||| r1.code ||| r2.code
  let g := r0.fixed &&& r1.fixed &&& r2.fixed
  let p := r0.points ||| r1.points ||| r2.points
  let k := r0.masks.1 &&& r1.masks.2.1 &&& r2.masks.2.2.1
  boundedAll r2.code (fun r3 =>
    if rowPass r3 r2.code r0.code s g && ((triplePoints b ||| (p ||| r3.points)) == 4064) then
      rightChoice d (p ||| r3.points) (k &&& r3.masks.2.2.2) != 0
    else true) d.rs

private def step2 (b : Bool) (d : Data) (r0 r1 : RowInfo) : Bool :=
  boundedAll r1.code (fun r2 =>
    if rowPass r2 r1.code r0.code (r0.code ||| r1.code) (r0.fixed &&& r1.fixed)
    then step3 b d r0 r1 r2 else true) d.rs

private def step1 (b : Bool) (d : Data) (r0 : RowInfo) : Bool :=
  if r0.upper ≤ r0.code then
    boundedAll r0.code (fun r1 =>
      if rowPass r1 r0.code r0.code r0.code r0.fixed
      then step2 b d r0 r1 else true) d.rs
  else true

private theorem maskValid_sound {d : Data} {n : Nat} {f : Template → Bool}
    (h : maskValid d n f = true) {i : Nat} (hi : n.testBit i = true) :
    i < d.num ∧ f (d.pcs.get i) = true := by
  obtain ⟨hb,hscan⟩ := Bool.and_eq_true_iff.mp h
  have hlt : i < 4096 := by
    by_contra! hge
    have hz := Nat.testBit_lt_two_pow ((of_decide_eq_true hb : n < 2^4096).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hge))
    rw [hz] at hi
    cases hi
  have h' := scan_sound _ 12 n 0 i hscan hlt hi
  simpa only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] using h'

private theorem list_fold_bit {A : Type} (xs : List A) (f : A → Nat) (m i : Nat) :
    (xs.foldl (fun a x => a &&& f x) m).testBit i = true ↔
      m.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_and,Bool.and_eq_true,List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨ha,fun y hy => hy.elim (fun e => e ▸ hb) (hc y)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,hb x (Or.inl rfl)⟩,fun y hy => hb y (Or.inr hy)⟩

private theorem rightChoice_sound {d : Data} (h : rightValid d = true) {p m i : Nat}
    (hi : (rightChoice d p m).testBit i = true) :
    m.testBit i = true ∧ rightOK (d.pcs.get i) p = true := by
  obtain ⟨hm,hmask⟩ := (list_fold_bit _ _ _ _).mp hi
  refine ⟨hm,List.all_eq_true.mpr fun y hy => ?_⟩
  by_cases hy' : p.testBit (y.val+5) = true
  · simp [hy']
  · have H : ∀ j : Right, (4064 : Nat).testBit (j.val+5) = true := by decide +kernel
    have hs := H y
    have hybits : y.val+5 ∈ ((4064 ^^^ p) &&& 4064).bitIndices := by
      apply Nat.mem_bitIndices.mpr
      simp [Nat.testBit_and,Nat.testBit_xor,hs,Bool.eq_false_iff.mpr hy']
    have hbit := hmask _ hybits
    have hyi : y.val + 5 - 5 = y.val := by omega
    rw [hyi] at hbit
    have ha := (maskValid_sound (List.all_eq_true.mp h y hy) hbit).2
    simp [ha]

private theorem find_bit {n : Nat} (h : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra! H
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Bool.eq_false_iff.mpr (H i)]

private theorem fold_max_le (xs : List Nat) (a m : Nat) (h : a ≤ m)
    (hx : ∀ x ∈ xs, x ≤ m) : xs.foldl max a ≤ m := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    exact ih (max a x) (max_le h (hx x List.mem_cons_self)) (fun x h => hx x (List.mem_cons_of_mem _ h))

private theorem canonical_pass {b : Bool} {d : Data} {l : Labels} (hn : Maximal b l)
    (ha : ∀ a ∈ d.actions, checkAction b a.1 a.2 = true)
    (f : Side) (r : RowInfo) (hr : r.code = rowCode l f)
    (hmeta : rowMeta b d r = true) (active : Nat)
    (hprev : ∀ i, active.testBit i = true →
      ∃ a, d.actions[i]? = some a ∧
        ∀ g : Side, g.val < f.val → moveCode a.2 (rowCode l g) = rowCode l g) :
    r.upper ≤ rowCode l 0 ∧ r.bad &&& active = 0 := by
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
      simp [h,hi,not_lt.mpr hle]
    · simp [Bool.eq_false_iff.mpr h]

private theorem fixed_evidence {b : Bool} {d : Data} {r : RowInfo}
    (hmeta : rowMeta b d r = true) {i : Nat} (hi : r.fixed.testBit i = true) :
    ∃ a, d.actions[i]? = some a ∧ moveCode a.2 r.code = r.code := by
  simp only [rowMeta, Bool.and_eq_true, beq_iff_eq] at hmeta
  rw [hmeta.2,maskList_bit] at hi
  cases he : d.actions[i]? with
  | none => simp [he] at hi
  | some a => exact ⟨a,rfl,by simpa [he] using hi⟩

private theorem step_sound {b : Bool} {d : Data} {l : Labels}
    (hv : Valid (words b l)) (hn : Maximal b l)
    (hshape : shapeOK b d = true) (hsort : SortedRows d)
    (hseed : ∀ i < d.num, coneOK b (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true)
    (hrow : ∀ r ∈ d.rs, rowValid d r = true)
    (hRight : rightValid d = true)
    (hs : ∀ r ∈ d.rs, step1 b d r = true) :
    ∃ cs, checkColors (words b l) cs = true := by
  have shape : (d.actions.all (fun a => checkAction b a.1 a.2) = true ∧ rowsCover b d = true) ∧
      d.rs.all (rowMeta b d) = true := by
    simpa only [shapeOK,Bool.and_eq_true] using hshape
  have ha := List.all_eq_true.mp shape.1.1
  have hm := List.all_eq_true.mp shape.2
  have findRow (f : Side) : ∃ r ∈ d.rs, r.code = rowCode l f ∧ r.points = rowPoints b (rowCode l f) := by
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp shape.1.2 _ (rows_match hv f))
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
  have pass1 : rowPass r1 r0.code r0.code r0.code r0.fixed = true := by
    have H := canonical_pass hn ha 1 r1 e1 H1 r0.fixed (fun i hi => by
      obtain ⟨a,hget,hf⟩ := fixed_evidence H0 hi
      refine ⟨a,hget,fun g hg => ?_⟩
      have he : g = 0 := Fin.ext (by omega)
      simpa only [he,e0] using hf)
    simp only [rowPass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨by rw [e1,e0]; exact rows_sorted hn 0 1 (by decide),by rw [e0]; exact H.1⟩,
      by rw [e1,e0]; exact rows_separate l 1 0 (by decide)⟩,H.2⟩
  have pass2 : rowPass r2 r1.code r0.code (r0.code ||| r1.code) (r0.fixed &&& r1.fixed) = true := by
    have H := canonical_pass hn ha 2 r2 e2 H2 (r0.fixed &&& r1.fixed) (fun i hi => by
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
    simp only [rowPass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨by rw [e2,e1]; exact rows_sorted hn 1 2 (by decide),by rw [e0]; exact H.1⟩,?_⟩,H.2⟩
    rw [e2,e0,e1,Nat.and_or_distrib_left,rows_separate l 2 0 (by decide),rows_separate l 2 1 (by decide)]
    rfl
  have pass3 : rowPass r3 r2.code r0.code (r0.code ||| r1.code ||| r2.code)
      (r0.fixed &&& r1.fixed &&& r2.fixed) = true := by
    have H := canonical_pass hn ha 3 r3 e3 H3 (r0.fixed &&& r1.fixed &&& r2.fixed) (fun i hi => by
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
    simp only [rowPass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨by rw [e3,e2]; exact rows_sorted hn 2 3 (by decide),by rw [e0]; exact H.1⟩,?_⟩,H.2⟩
    rw [e3,e0,e1,e2,Nat.and_or_distrib_left,Nat.and_or_distrib_left,
      rows_separate l 3 0 (by decide),rows_separate l 3 1 (by decide),rows_separate l 3 2 (by decide)]
    rfl
  have hp : r0.points ||| r1.points ||| r2.points ||| r3.points = rowsPointUnion b l := by
    rw [p0,p1,p2,p3]
    simp only [rowsPointUnion,allPoints,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,
      List.foldr_nil,Nat.or_zero,Nat.or_assoc]
    rfl
  have cover : ((triplePoints b ||| (r0.points ||| r1.points ||| r2.points ||| r3.points)) == 4064) = true := by
    rw [hp,support_rows hv]
    rfl
  have s1 := hs r0 h0
  simp only [step1,if_pos top] at s1
  have h10 : r1.code ≤ r0.code := by rw [e1,e0]; exact rows_sorted hn 0 1 (by decide)
  have h21 : r2.code ≤ r1.code := by rw [e2,e1]; exact rows_sorted hn 1 2 (by decide)
  have h32 : r3.code ≤ r2.code := by rw [e3,e2]; exact rows_sorted hn 2 3 (by decide)
  have s2 := boundedAll_sound _ _ _ hsort s1 r1 h1 h10
  simp only [pass1,if_pos rfl] at s2
  have s3 := boundedAll_sound _ _ _ hsort s2 r2 h2 h21
  simp only [pass2,if_pos rfl] at s3
  have s4 := boundedAll_sound _ _ _ hsort s3 r3 h3 h32
  simp only [pass3,cover,Bool.true_and,if_true,bne_iff_ne] at s4
  obtain ⟨i,hi⟩ := find_bit s4
  rw [hp] at hi
  obtain ⟨hmask,hOK⟩ := rightChoice_sound hRight hi
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_and] at hmask
  obtain ⟨⟨⟨ha0,ha1⟩,ha2⟩,ha3⟩ := by
    simpa only [Bool.and_eq_true] using hmask
  have H0 := maskValid_sound (List.all_eq_true.mp (hrow r0 h0) 0 (by simp)) (by exact ha0)
  have H1 := maskValid_sound (List.all_eq_true.mp (hrow r1 h1) 1 (by simp)) (by exact ha1)
  have H2 := maskValid_sound (List.all_eq_true.mp (hrow r2 h2) 2 (by simp)) (by exact ha2)
  have H3 := maskValid_sound (List.all_eq_true.mp (hrow r3 h3) 3 (by simp)) (by exact ha3)
  obtain ⟨hc,hb⟩ := hseed i H0.1
  apply template_sound b (d.pcs.get i) l hc _ hOK
  intro f
  have h : f.val = 0 ∨ f.val = 1 ∨ f.val = 2 ∨ f.val = 3 := by omega
  have h' : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 :=
    h.imp (fun h => Fin.ext h) (fun k => k.imp (fun h => Fin.ext h)
      (fun k => k.imp (fun h => Fin.ext h) (fun h => Fin.ext h)))
  rcases h' with rfl | rfl | rfl | rfl
  · apply fastSide_sound hc hb
    simpa only [e0,p0] using H0.2
  · apply fastSide_sound hc hb
    simpa only [e1,p1] using H1.2
  · apply fastSide_sound hc hb
    simpa only [e2,p2] using H2.2
  · apply fastSide_sound hc hb
    simpa only [e3,p3] using H3.2

private theorem profile_sound (b : Bool) (d : Data)
    (hshape : shapeOK b d = true) (hsort : SortedRows d)
    (hseed : ∀ i < d.num, coneOK b (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true)
    (hrow : ∀ r ∈ d.rs, rowValid d r = true)
    (hRight : rightValid d = true)
    (hs : ∀ r ∈ d.rs, step1 b d r = true)
    (label : Nat → Fin 5) (hv : Valid (innerLines (profile b) label)) :
    ∃ cs, checkColors (innerLines (profile b) label) cs = true := by
  let l : Labels := fun j => label (bare b j)
  rw [← words_inner b label] at hv ⊢
  obtain ⟨k,⟨e,he,hm⟩,hn⟩ := max_relabel b l
  have hk := valid_masks (words_bound b k) (affected_valid he _ _ hm (space_of_valid (words_bound b l) hv))
  obtain ⟨cs,hcs⟩ := step_sound hk hn hshape hsort hseed hrow hRight hs
  apply result_color _ (words_bound b l)
  apply pullback he
  change stateOf12 (words b k) = (stateOf12 (words b l)).image (map e.toEmbedding) at hm
  dsimp only
  rw [← hm]
  exact color_result _ _ (words_bound b k) hcs

private theorem seed_sound {b : Bool} {d : Data} (h : seedValid b d 0 d.num = true)
    (i : Nat) (hi : i < d.num) :
    coneOK b (d.pcs.get i) = true ∧ checkedBans (d.pcs.get i) = true := by
  have hv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i
    (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  exact ⟨fastCone_sound hv.1,hv.2⟩

private theorem seed_join {b : Bool} {d : Data} {s n m : Nat}
    (h : seedValid b d s n = true) (h' : seedValid b d (s+n) m = true) :
    seedValid b d s (n+m) = true := by
  have e : List.range' s (n+m) = List.range' s n ++ List.range' (s+n) m := by
    rw [List.range'_eq_append_iff]
    exact ⟨n, by omega,rfl,by simp⟩
  unfold seedValid at h h' ⊢
  rw [e,List.all_append,h,h']
  rfl

private def pack0 : Packs :=
(.branch 1280
(.branch 640
(.branch 320
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 116 0xd4000003c4ad831743c5230000000d400000069e96a235c440d0000000d4000003585afaf0a340c30000000d4000000ebf45c281d68a60000000d4000001ee14ab735a84230000000b8000003e26bd6281c68c30000000d40000031acdee750408930000000d4000002bea039917c650b0000000d40000034a5a1f04eb88930000000d4000003c262d58ad340a30000000d4000003326d98216068990000000d4000002cd8a0e855b888b0000000d40000029d0a8c052b08930000000d400000351e4af3312640b0000000d40000023d4e55aa20688b0000000d400000347485e215b888d0000000)
(.leaf 116 0xd4000003bd0e950a9a60a30000000d40000033151b30f6465070000000d40000033ea53b915c650b0000000d400000379487bcf5340a90000000d4000002342911d3a665190000000d4000003d899b8322cc5230000000d40000034bd39e83a5652a0000000d4000003e49cd48a6321230000000d4000002e25cc28563088b0000000d4000002e9c8f6343468a60000000d4000003749d9bcf4b21290000000d40000033aa119832c65130000000d4000002ccce42a760888b0000000d4000003b264d50a9a60a30000000d4000002f67697c41b088b0000000d4000002c21f4f21eb88930000000))
(.branch 16
(.leaf 116 0xd4000002e8c8562e3468a60000000d4000002e1d3328f5c65070000000d400000251ab462319680b0000000d4000003bc6897541c688b0000000b8000003e94b162cc468c30000000d4000002e26343ad5c08c50000000d4000003d0a3381d2c65490000000d4000003cc299554e264230000000d4000001ee2995d2d444230000000d4000003a85bded0d440c30000000d400000376ac3b915b850b0000000d4000003e811af316465070000000b80000034f4aae7198888b0000000d4000000ab9fd2c0d340c30000000d40000029ecacc772888930000000d4000003e4253310ec65130000000)
(.branch 16
(.leaf 116 0xd40000007d8d4c295c68930000000d400000353027304eb88930000000d4000003ca5e4221eb888b0000000d40000014ce9ee774085070000000d400000354233e9e3465320000000d4000003c270afd59b88950000000d4000000dfc09ae51c68990000000d4000003d4a3d383ac65190000000d40000016748b3cd5b88a90000000d4000002c27ace855b88930000000d4000003d8ce4c21ec68930000000d4000002bca11e835c650d0000000d400000370d52f0f6465070000000d4000002913695aecb280b0000000d4000001d9b9a9c2d2c40b0000000d4000002a191998f2c65070000000)
(.leaf 116 0xd4000001c26857aef588a60000000d4000002ae317a712b85070000000d40000004d8a76742b888b0000000d4000002c67059a1eb888b0000000d4000003c26d43ad5b88c50000000d40000016f0d73895bc8a90000000d4000002bd917e4f5885070000000d4000003c49b1a9ac685430000000d4000003d98a7a8aa340a30000000d40000007ca3371e2c650b0000000d40000017ae53b962c05070000000d4000003dcce6a88d440a30000000d40000034a5a1a05eb888b0000000d40000013c21a3e35c65250000000d4000002c67f4321eb888b0000000d40000014f591b8363850b0000000))))
(.branch 32
(.branch 16
(.leaf 119 0xd40000000c6c7e8e838d1460000001a8000000f84223ad415a21c0000003500000019d50f0f89a328380000005180000021dea0e651868c30000000b800000007543e0a438ca1a0000001a80000008c9e1688575a2a400000006a0000009f94b1feaf42a280000000d4000003d8b33a11ec650b0000000170000006a4cea343e8d10e000000035000000af605569c30a04c00000006a00000060d7a616adc46280000000d4000003bca5219744054300000001a800000197ecbd503ad164000000035000000ed2d6706e81945400000006a000001443bbd5a32140580000000d40000034f4a7a055b888b0000000)
(.leaf 119 0xd400000055c2fac3038ca160000001a8000000d09b50687ce221c00000035200200063d78aac4da06280100006a4100003d194b998c065070800000d400000057d422606b8ca2a0000001a800000009d47cd0d6e1588000000352002001ee8558c469a05500200006a4000101ad578f1a1c05070000200d4800800442ad5c6600ca0e0020001a8000000f12c6b1886e141c00000035208000035fa3ea951a20584000005180000037708bbd41b88990000000b80000004a0ed580a3ed116000000170000000be0390a8391a24c000000350000001d8a72ad682344580000005c0000003e26ac2055c68c30000000))
(.branch 16
(.leaf 119 0xd40000006a4c1636b08d10e000000185000000ef2a5d14c62150c000000350000001dd53094e0e328980000006a0000003b2341ee41d88930000000d40000001f07c845abad1340000001a8000000f091ab81675a22c0000003520000813519a35170b41180002006a0000003a8291f52e465260000000d48008006b2709e4c5611160040001700000005f1e1cd056e228c0000002e00000003c59910fa2328580000005c0000002c2728c3166688b0000000d5000000ca4e425ec4099160000011700000007c62a6a1472a30c000000350000001f53909620dc44380000006a00000003951f4621c65070000000)
(.branch 16
(.leaf 119 0xd4000000236111de33ad1160000001a8000000c84a5e14c6e1438000000350000001f406a710ae345480000005180000026eca0e052d68a90000000d4000000584f518784cd10e0000001a80000001527ab0c8f3142c00000035000000174642f5072344380000006a00000013834b9f22565510000000d480080075a2d1d3430ca0e0020001a8000000a8440d65c0e148c000000350000000cec447570e544380000006a00000017a1c2291a3850b0000000d40000006979a9843e7110e0000001a8000000d49703bd60e221c000000354000002f4e67baa11064580000046a4100003a956ae405961070800000)
(.leaf 119 0xd48200004b8fc9d1624c152800000146000000d0746fc1d8e151400000028c000001d46b0b2176b2918000000518000003aa15831d1c650b0000000d5000000cc3b3aca62688160000009a8000000d491d383e6e221c000000352000081e359dd08ac428380001006a000000370152e1f9c65070000000d40000006f610a6503ad1260000001700000001ba674f0d0e142c0000003520000817e523141bc868580002006a41000033f4297750829870800000d400000053f458389d0d12c000000185000000bd27bd8c8b014640000003520800019dea7d4c0c328384000006a4000102f7b995bd1444260001000)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 119 0xd4800020662cf532e288816000040170000000b36298a138e224c000000352000080fea77ac46a205500004005180000032fc0b31763850b0000000d48008002be07a53030ca0e002000170000000f89163d106ea22c00000028c0000014ee131a2adc44580000005c0000002e4a1c182ec65190000000d40000002f4439d8437ca260000001a8000000941633b940ea22c00000035000000195e047a90e328a80000006a4100000cdaf55a0e0888b1000000d400000053c182ec9c71154000000170000000cc8956684b1a28c00000028c0000018f97c790ac346280000005c000000372689bd41c68990000000)
(.leaf 119 0xd400000009572f0c5d70a1c0000001a8000000af83d4c857a22a40000003500000003132a8260fb44580000006a4000103cc2b9514e264230001000c28000006a4c4238f26810e000000170000000bc9e84c256f222c00000028c000001af850cc275c45880000005c0000002e0728c055c68870000000d40000000d546602c698a0e000000146000000f2845898bae141c0000003500000002e8cd1d983428380000006a0000003ca991ae2c3850b0000000d40000006644885423ad10e0000001850000009c90158ac79a21c0000002e000000035e6a8d462344580000005c00000003ca43e9a1d65130000000))
(.branch 16
(.leaf 119 0xd4000000642a11f2f094a0e0000001850000005e578de6b9014a40000003500000018ce42b10ceb44580000006a4000101c232fad4c988230000200d4820000799572e0cc21a16200000170000000189ad09e571a21c0000002e00000013d099d288f328380000006a4100003e4a3d4521c65230800000a300000045f2e343a3aca460000001a80000004f0984fcd719438000000352000080d617c7a90e028380001006a00000027b884e211d68870000000d48000202cef3a8f01762540000101a8000000d498d4083b1a23400000030a000001593109e2ac344380000006a0000000599cc2f2c3a5130000000)
(.branch 16
(.leaf 119 0xa30000001b37e335858d1520000001a8000000d499c3abc11a21c000000352000081ea5217738182b080010005180000013a371999ec65430000000d4000000064ca865608d132000000170000000b01ef70157a221c00000030a000001e6543b29ed82a180000005c00000017d19175303850b0000000d40000003bb9425c98951160000001a8000000a3b29cd03ba22c40000002e000000031315822aeb44680000005180000034499bf036385620000000d4000000563a2e0c6b98a1a0000001a800000087e213a868ea2c400000028c000001292d670589a04680000005c0000002c0b62c0f5b85070000000)
(.leaf 119 0xa30000005d133a885e60a160000001a9000040d287568a32ca04c0002002e2000081aa4e1147d1c29180000806a0000002e41c2f1e2b85340000000d40000006e4750682bad1320000001a8000000cfaa5c10676141c000000352002001a255cc03a4868c80200006a00000016a640ef703c8870000000d4000000742a31e06b8ca4a0000001a8000000b382b3bd0ce224c0000003500000010ea53a309dd44580000005c0000000694c4c2bdf68930000000a30000006a4f41c6a58d10e0000001a9000040d528eefc1b0b42c00010028c000001d60ac1b1ae328580000006140000031b0a7c74eb08870000000))))
(.branch 32
(.branch 16
(.leaf 119 0xa300000047b957ecac0d1c2000000170000000109aa51d679a31800000030a000001ba407969ce328380000006a0000003cca83591f385070000000d4000000584341dc8471116000000170000000684e33a6c7a150c0000003500000003d86a614cf344380000006a0000003e9531603dc65070000000d5000000cca95a8ec2761540000003a9001000d38b63dd16ca04c0080002e0000000353d31aa81c4458000000614000003cace5ea0e568b20000000d40000006bf90a54338d10e0000001a9040000fa98b47034d03250000003500000014e07295072344580000005c000000319c8ae2743e88b0000000)
(.leaf 119 0xd400000068f96a8433b11160000001460000001a266f9332c844c00000030a000000a51dc14eef32858000000518000003cc131f62ed85230000000d48000207b9414e66521a160000801a8000000560788a438e942c000000350000000b5e44758fa344380000006a4100003467f558aa280a94000000d40000000f95a442e070a0e0000001a9000040ec5daa85c51110c0000803500000018d05797872344380000005c0000002910f50095bc88d0000000a3000000684ba9852e611160000001850000000fe3547ea89824c000000350000001b93029d0ceb44380000006a4004002c3f08ee41b088e0020000))
(.branch 16
(.leaf 119 0xd4000000684d42beb07110e0000001700000005a5678dc58f148c0000003540000034ff84d6341064980000046a0000002b4b91a635f85250000000b80000006a485060a37510e0000001a8000000d582d79c672a22c0000003500000002933a967cf3445800000051800000167c8d2cf5b08a90000000b80000004e0d1ac5e3cd1a40000001a8000000b09ea303599a23400000028c0000009e87097cac345180000006a00000021fcb432b0568990000000d5000000d321cc542f099160000011a8000000a442b3b970e224c000000354000002e5c56f6850264980000046a00000029ec04fa83468990000000)
(.branch 16
(.leaf 119 0xd400000057390bd4338d1860000001a8000000d497d30e0d2a21c0000003500000003d50b9610de28980000005c0000003e242bf455b888b0000000d48000206a847ce23d85a260000801a80000009c9b9588675a22c0000002e00000014f07bd10adc4458000000614000000749dcfe364e5190000000d40000002e2fc6c1338ca160000001a8000000132a5d1886e141c000000352080001ea5a5219d0868a88000006a0000002b07e5c09ac688d0000000d48000203e35a5c88b31016000080185000000b09887793a1a21c00000028c000000b11ec7bbb2044580000006a0000000466f546e1b88870000000)
(.leaf 119 0xd40000005c4b8a843e7110e0000001700000000fad0ea6876144c0000003500000003ba56822adc44680000006a4000103cc9ea211eb850b0000200a30000000e4d6ac518cd18c000000146000000eb6463b447194940000003500000016707a750cdc46180000006a400400343e277541b088b0020000b80000002648ba712b8d1520000001a9040000ef51a549f91110e0000003520000809dfafc0c1632a180001006a0000003522272c19ba88b0000000c2800000295ee4531f0ca0e000000170000000cc9958cbc12a22c0000002e0000001ec85ac107734438000000518000003bab198632865430000000))))))
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 119 0xd48000200dec953e5a688260000401a9000040f3509d2538ca04c000200350000001a9202dd58dc44680000006a4000100c6b3ba715885070000200d40000006b016bd4338d116000000146000000eeac2678cb1950c000000352080001a7a8bc0571c29620000006a4100000dd828e851c68932000000d400000029c5e342ef70a1c0000001a80000005c0b8d86675942c00000028c0000014fc14dc2ae34468000000518000003b4b19e8ba465640000000d40000002b0b15c7f09910e0000001a8000000d12ec7c0d9594640000002e000000108c7eb02eeb44580000006a40001033abf82c385654a0002000)
(.leaf 119 0xa30000005e48d2b09e8d11a000000170000000eb5023f8d7194940000003500000011f073b108fd44c80000006a00000006f1f341833a5070000000c28000002de3e6831d60a0e0000001a8000000b89013ea571a234000000350000001af07a950ce344580000006a4000100cda74ea15868930000800d40000000a9384735870a1a0000001a8000000d499c4a166ea21c0000002e0000000be1299c8adf29480000005c8000005ddcee22b304c8d0000008d48200007a931a795870a588000001a80000003c4ca50146ea2640000003500000008d844778cde44580000005c00000029d0a0f077b888b0000000))
(.branch 16
(.leaf 119 0xc28000002d2b9e8e5c60a0e0000001700000000f2a5c1cd76141c0000003500000008466873bc2544380000005180000007a729ae41c68c90000000d40000002c4cbd8ec69510e0000001aa000001f09777023ac224c0000013500000001a50f161ceb29880000006a00000034ead22119b85070000000d40000005c90e5d3838ca160000001a8000000a77307a13ce221c000000354000003a346ccf851a04380000026a0000001326072ee1ca8870000000c280000043d9c9d42c0d1620000001a9000040f623ab90165841c00008028c000001e3c6aed0d5c45480000005c00000017da115d303a50b0000000)
(.branch 16
(.leaf 119 0xa300000029c62c4c6b70a16000000172000001a7c41eac4ca324c000004350000001a12d561a12c44580000006a0000003eaa3301c1c65070000000d48200002cec7461eb98a46800000146000000f2ac2678bac150c0000003500000014e0589d4ae344680000006a40001013dede3194465430000200d400000052c15058337910e0000001a8000000d09e2b88675a21c000000350000000a51c8fa90dc28c80000006a00000006ea1d5f303a50b0000000d40000007c4552b6278d116000000171000040cd2fe8d1d161524000800350000001f52047620de44380000005c00000006662a1f503c8c90000000)
(.leaf 119 0xd5000000f9462fdc547084c0000041a8000000bd82b59846e222c000000352000081e6c15eec69a22280010006a00000017b19e283bb85070000000b9000000bd291afe14899160000011a8000000b072b3a166e222c000000350000001e5099148d2b2a180000006a400400059f6ae4459680b0020000b80000002ee634306570a260000001a80000005f467d00bce141c0000003500000010f07d710ceb44580000006a4004001712b87073e2d0b0020000d40000000d2b35864498a0e0000001aa000001b372e5c1a88322c0000023500000002a51fc317632870000000518000000af9599b12c65250000000))))
(.branch 32
(.branch 16
(.leaf 119 0xd400000023291ecc3b8d1260000001a9000040f2e89eb434d030c000800350000001613f0754c3b44580000005c00000006ea1d4531ba50b0000000d40000005f8b8a84267110e00000014600000088047e98c75948c00000035208000160c5ab142cb40584000006a000000057ca9f651ba8950000000b80000002d0339da4474a260000001a8000000318bd09856e2234000000350000001793c6732ae344680000006a4004003dd0ab186bb40aa0040000d40000002f351ec833aca0e0000001aa000001978dab9ca69904c000002350000000393139a2a1d46480000006a0000003794b54219c68870000000)
(.leaf 119 0xd40000006e2909e52b8d12a0000001a8000000e8546318d719494000000352000081ddc14f6b8a222280010006a00000029d887ea0e388870000000d40000002f446452378ca160000001a800000054983cb066ea28c000000350000001a93508c7d2344380000006a4004002fda2eec158688b0020000d400000056445a5e338d11600000018500000037c7d4a83ce22c800000030a000000b58f914c79828380000006a8000006e9cc6285620c8b0000008d4000000264fa2612b8d1c20000001a8000000ef290f02c759514000000350000001f032a7d381d445800000051800000341dd9894e328190000000))
(.branch 16
(.leaf 119 0xd40000001562e331dd70a4a0000001a8000000f09c13aa075a34400000028c000001e6543b31edc2a180000006a00000014e2d2e181bc5130000000b800000074c2b0622b78a460000001700000001de2b59546e222c00000035000000119197178d2b44380000006a4004002bda2f2c158688b0020000d40000002ee5a6023370a0e0000001850000004fcbe5c44799464000000350000001dc403b310e528380000006a00000014a191a62eb85260000000d48008007895d2f60c05a160040001aa000001b097c3c17ae224c00000128c000001d078cd457232a280000006a00000031b0a11b43d688b0000000)
(.branch 16
(.leaf 119 0xa3000000684f4fe09d711a20000001a8000000ae044698d7194940000003500000015c587cf9a232a480000006a4000103dc2a8c951b28130000800d40000002d4c7e0f838d10e0000001460000001f52d4da571a29400000035400000367e54d58a8264c80000086a0000001606bf00d5d888d0000000d4000000232ef587c48d10e0000001a8000000560c43b988e941c000000350000000a71690c8ddc28580000006a4000101585cfaf06321430000200d40000006361f054337d10e000000185000000ec297760dd1946400000035000000085f1983076329280000006a00000005f1f229983a5070000000)
(.leaf 119 0xb80000001f055ac8b3cd1940000001a8000000a4621fabe8e221c000000350000001f0561603b1c28680000005180000015999fa322c05250000000a300000005ba66cd1d8ca4a0000001a8000000f926c8c23b294c40000003540000030ac43d1f15064580000046a0000002100d4e273ba88b0000000d40000000e93bc686870a32000000146000000f4c793e86ae22c4000000352080001ea1a3d5910c69190000005c80000075260bf31144c990000010d40000005794e60c2b8ca1a0000001700000003e3f83916b5a2a8000000352002000af99d83c0c345180400006a00000021d8a17851d68870000000)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 119 0xd5000000cf462f5a5468846000000946000000e84c6e61cae15140000003500000019f561188aec28a80000006a00000002753e21d5ca5450000000d40000000d4b5c5ea07110e0000001a80000004f8a5d9c676142c000000350000001664cfa01f9c28380000005c41000018dee85d4e4280d1000000d48200006895a0f2ec6428a200000171000040d126fdc2b2604a4000400350000001ba118ba98e328d00000005c4100002ef10973d0961294000000d482000057d4c2fe438ca161000001aa000001742b8b86271102c0000013500000015e508f81ae32a480000006a40001034a9dfa11eb850b0000200)
(.leaf 119 0xc28000007405b1fc6b8ca16000000170000000109dd0aa66ea254000000350000000b3160ace1dc28580000006a0000003d7885ec19b88870000000d40000006e9562c073b0a0e0000001a8000000cc2f4c625d194700000003520000812a4f79786590b080010006a0000002e8cf5421f468870000000d400000027073bde34aca160000001a9001000f92a44ce510b50c00800030a00000159204f7a9a344380000006a0000002e43b1f195c652a0000000d400000027c422ea438ca32000000146000000ed2c66b847594a40000003500000014f053978ce644580000006a4100001e4a4d783290d0b1000000))
(.branch 16
(.leaf 119 0xd48200007a969482336622c2000001a8000000109f93aa66ea2c4000000350000001bd31075ac2344580000006a0000002b062f3055c68990000000d5000000ce4da140e7c99160000011a8000000d12e45c0b959464000000352000081677bba917322118000100518000002918a9c35ac68870000000d480002069daef5159302460002001a900100077cd94a2b4a028c0200003520000803d52f38b97168580002006a00000014fee34119b850b0000000d40000007a943986458ca1a0000001a8000000c6c01cbd06e222c000000350000000a6acfa01f9c28380000006a00000014629d5b1bd850b0000000)
(.branch 16
(.leaf 119 0xd40000006af90bd8337110e0000001a80000001499ec1166f221c000000350000001ba558b07cec28380000006a0000002c25acc0563888d0000000a30000002d07a5e62c8ca1a0000001a8000000ce98bc1c671a21c0000003500000008c158b3e0e344980000005c00000033a6758212c68c30000000b80000007c0c5670ab791920000001a8000000a77284627d1a21c000000350000001d3a1c1ceae528680000006a4004000cce65420e868930040000d400000009d5e702ec70a1c0000001460000001ccc9ef90ae22640000002e0000000a60cc1b8b1f29180000006a4004003c4a9d638382d0b0020000)
(.leaf 119 0xd48200003a969c807435a2c2000001a8000000ab850d644d9948c00000035208000026dd334ab1940688000006a40040014d79a339462d430020000d400000058c81f5c83711160000001a80000001d98b06d512a32400000028c000001de3251b2ac346180000005c00000029d0753095be88b0000000d400000052215280a37910e0000001a80000004e7a47c3d7194940000003500000001f574a0e0e328580000006a0000002726e55a13d688b0000000d40000007b01c836358d11a0000001a9000040bbcc657dc4d108c0004003500000002f8cd1d9c342838000000518000003b0b63d89ac65490000000))))
(.branch 32
(.branch 16
(.leaf 119 0xd400000046022f4a63f4a8a00000014600000053eacee359d95840000003520020006f9947428d8449802000061400000344991ed2e385190000000c280000009d5c6c2f770a460000001a8000000a9f1b88756e14340000003520000802a53e95de6168980004006a4004000fcadee474305070010000d40000000e67c85563ad162000000170000000992bcb0c595941c00000028c00000025e53fb215c46480000005c000000171a4cf9b05650b0000000b800000056900f4e6bd0a0e0000001a9001000ef2ba075c10150c04000035200200074f53b220d84458010000518000003c49bbf62e885610000000)
(.leaf 119 0xd400000018fe1f5a83711a2000000146000000f09c1eb506e2264000000352000081e54f43686590a180010006a00000031b008ef41be88b0000000d40000000897d282c674a3200000017104000052e67e1738e14950000002e00000003750e821add28580000006a4000100e12a74d45b880b0000080b80000002c4fa2612b791460000001a8000000d5202c6c8d1941c00000030a000001e24debc17ac2b100000006a0000003b06a700d5d888d0000000d40000005897c450f470a620000001aa000001a7ccd6bc442324c000004350000001b8317b828dd44c80000006a4000103ac2675531c44130000200))
(.branch 16
(.leaf 122 0xd41001000752bcc1063a341c0010003508000005c148957c86ac8b0000001c2900004094eeab8146c22a40001002e04000100e63216540f89a30000080d410400000d2908dac15946600000030a4100002c48f0e6959610704000001a900004037cca3a146c224c0002000518000000687abf755c68c900000001a9040000f4eac78a071a35200000006a4000103589bfaf0cc21430000200146000000ef1aa7c1571a32400000005c4000100fda84e211d689300008001a9001000ef1ba554271030c01000006a00000027246558d3d688b00000001a8000000ccf0afc1591a26400000006140000006bcd6a2d1c408b0000000)
(.branch 16
(.leaf 122 0xc29001000ca846075e8c141c0020003504100000eaa310f644ed230200000d42000001d4901aaf891321c0000022e04000101e4b73041cd8d0b0000080c2a000001ad2108a7cc2161c000000b504100003e22b16281d68871000000b810010004ec7cc1783a261c0010003504004003563a13441b88990080000b810010001bf46cd1916342c00100035040040010fed10bc468d0b0004000d4100004011d8bd7d0cea28c00080030a4000100afa4747ceb05070000100b81001000f3640d8c736348c0010003524104003b9adca415141c30840000d410000400a65590f032b41c0000203504004000abc0d2e60ced0b0004000)
(.leaf 122 0xa31000040ea1419dab90842c00004035080000061e8f743426ac990000001b810000405772c4d191ab42c00002028c400010141b9ac7d58850b0000100d49040040ed2b3561f86048c80040035040040006f0b54281d688b0040000d410400004c7a6777e819548100000350400400059995c2224a9870004000c2a00000176623a886b132b000000230a4004000ac17a25f1b05070008000d410010004c582c38f13261c0010002e08000007708c5806a58c8b0000001d410400004ef74430e1a262c08000030a41000015c78b1e7e3210b0400000d410010001f55a52cc12b42c00100035041000035e6342a19c68874000000)))))))
(.branch 320
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xd41001000f6201e2c892b50c00100030a80000074bcd6330a04c990000008d4104000053e25d0c696341c0800003504000103aa332268ec65160000100d410400007a143d9c8d2b41c0800003504100002f00ad3e55c688d8000000c2900100008c5633ac65842c00200030a4100001d3ee4e099c08aa1000000c290000402bf1606f581942c00004035041000002fe9d066658d0d0200000c290400000ae5e3b087594582000003504004003a81116660cad070004000d410400008e83c699475a23600000035041000033fc440aa65898e0200000d41040000112c60f591ab4640800003504100001aa50f2c0758d230200000)
(.leaf 122 0xd42000001749f131e05ac22c000000750410000359c8ae343468938000000d41001000f29c8775a8d026802000035080000061e0a6350a6ac950000001d410400004f9035908d6270c080000350800000691c86aaf04cc8b0000001d410400003604c1b9832b41c08000035041000003e6c44222589b10200000d42000001b0901d4d0ea322c0000043504100002c2bb1f6959611a0400000d41040000750c47b8892b41c08000035041000015f03c0e6688d160200000a31000040f7641cec1b0b4b00001003504000101cf57341c268d070000080c29040000760278bd690261c1000003504000103dc1322610cad070000080))
(.branch 16
(.leaf 122 0xd41040000d39b530866e222d0000003528100005cfad5802a205930800008d410400005bf8c425d12b4a40800003504000102b3f2e1c58688870000400a31001000f12d4b81eac14c400200035041000035fd3b010f465074000000d42000001d4993a01c5eb21c000000750410000153ebd060e4688d8000000b810000404c4a651f461952800004030a4000102305f442d6029870000100d41001000f1101eec89ab43400100035080000061a8f1a6685cc8b0000001d4100004062c444d8f16344c0000203504100002c23742a19b88871000000d41001000f62258cc192b4940010003524100103ca339ad4e168231001000)
(.branch 16
(.leaf 122 0xa31001000312cee1a3a195440020003504000103ca0a7ae43b888b0002000d49040040d12ae504694b45840020030a4000102cf910e77ab21070000100d41001000eb521ccc192b50c00100035041000010c6313d644ad0d0200000d410000400bfa588f116342c000020350400400339c1422fad298e0008000b81040000eac359044fa342c0800003524100103e8ac17bc252d0e1002000d410400005b994c1d9b034c808000028c40040033298ba58b1418b0008000b8104000013754885d1a348c0800003504100002b80c41a1e668938000000d41040000ce995708471a21c8000002e04004003ad891646458d230004000)
(.leaf 122 0xb81040000eb6219a4596348c0800003504004002c7a0e9fd5340960100000d49040040d627ee843ac850c2001003504004002b1a050ae44c9870004000d42000001ac99c2cb471826800000070a4000102afe070cd5b210b0000100a310000405ac7633c4cc843400004028c4000100c1bfb9a8c5688e0000400d410000401bf70d0b036261c000020350410000033af422d0568871000000a31001000e9bdac066a11744004000352410400344ab9457a02d151040000d41040000eae05ca3196341c08000030a41000015fe0b1cceb050b0400000a3100004053fd4b1a56c142c00004035041000005899ec7c23a50b4000000))))
(.branch 32
(.branch 16
(.leaf 122 0xd410400000b74e035912b4340800002e04000101d8503bf064ad070000080d41001000d528cc1d832b42c0010003504100000d4b88ee11ba5230400000d41000040a3f3160b3ae22380002002e04000100ad4467380ead130000080d49040040f2e0d6a8b85a04c40020035040040026a99f05ce3050e0080000d41000040b1203e2c89a3434000020350410000133a0f2f19c68871000000d41001000d299d0c8775a24c0200003504000101c40997f066ad0b0000080d41000040588944cf832b4c40000202e241040019ff212e420a98b1008000d41040000ee0c50a8e92a74408000028c4100003b32888dd1141930400000)
(.leaf 122 0xd41000040710e46b8896342c0000203504100003a380d496258d130200000d410000405a570b1c58e9434000800350800000591885ead058c870000001c29040000aa610bafd81948c10000035040001004c6a74743388870000800d42000001af4488bba1e161c00000075040001033bc280d5a4298e0000100a3100100029e0e89f462150c0020003504000103a06cdc06658d0d0000080d49040040f52733a2cec848c40020030a4004002b31f40ad2909870008000d4a000041707ba555187302c00010075041000022b5111be2665230400000b81000040dea25e0c196341c0000203504004002b3c2e3156089aa0004000))
(.branch 16
(.leaf 122 0xd41000040e8435cef11a342c0000203508000006980be221f44c870000010d42000001a4221eb321a322c000000752410010344bb1e97858d1a2001000b81001000544dac2cf1e342c00100035041000019c2a14e424e9870200000c29040000d48e98bd390221c4000002e08000007e264430715cc930000001d4a040001f44ca6a5ced102c2000023504000100d9d0e6e60cad070000080d410000403d2c1cb4193b5840000203504100002c4bb1886668d250200000d4104000058dec52589e342c08000028c4004000ae1695dce305230008000d4100100028791e2f917342c0010003524004100b19ad2c44089870010400)
(.branch 16
(.leaf 122 0xd410400002ae033be071944c10000030a41000002bcd7a68d3408b2000000c2900004019d52f3e56c841c0000403508000005e2705ef1158c870000001d410400004c462c27d1626a408000035041000007cad81c2c171071000000c2900100067cde0aace0a61c00200035040001013118b0e3c589870000080d420000018fabca05097161c0000007504004003ac110e6b1c650e0080000d410010001aa9582f410b41c01000035040040027a7e50219d688b0080000d41000040ea159f02993343400002035040001014163c46748ad160000080d410000403d8a84d953626980000202e04100003cc88a617458d0b0200000)
(.leaf 122 0xa310010003a7732a858117240020003504004003505332f644ad0b0004000b81040000d60686250b2a61c0800003504000103e8cd4c21f468870000800b82000001b899da0c553321c0000007504000102615334070fad070000080b81000040d10ee53419eb42c0000203508000005d08853e884ac8b0000001a310400004f7a607bd81950c1000003504100003722277b434a8998000000b810400002a8d1ebc19a350c08000030a4100003eaa5109ddb21072000000b810400005c6f1e20d96342c08000035040040002a7c3ae6458d0b0004000d4a000041ae6fc6708a1942c00008235040040032e57703064ad070004000)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xc29000040eab1489a3a1948c00004035040040037b1170318d8d070004000d410010000af5191889634340010003504004003786a1a44c5688b0080000d4200000185621c4b897324c00000070a400400257d111ebe3210b0008000d41000040e8c41dec636348c0000203504100003385ae47565298e0400000d410000401354588e11ab4340000203504000103a360773c0cad130000080d41040000d3d6550819e261c08000035040040019fc2b3656029aa0008000b8104000074422cdd11a262c08000028c4004003e8117640752d340020000d42000001c683584c293b21c0000007504004000c4be943067ad290004000)
(.leaf 122 0xd420000017c9110e2e5632a4000000750400400358c9422e44a9870004000d4a000041fadce145a90b03800010075040040007a64633305cd130004000d41001000b018b30d6a1a23801000035080000061e1663b0a7ac990000001d41001000c8f15e8e032b42c0010002e04000101f854380a65cd070000080d42000001d28547660dd941c00000430a4004002b21f9aad49098d0010000d41001000f120f521996352400100035040040020dce54211d688b0100000d4a040001d54be304461944c2000023528100007593a7a9a9b440b0800008d410010009b9a1388475a21c0200003504004003a18cb806658d290004000))
(.branch 16
(.leaf 122 0xd4200000166c2b0bba16324c0000007504004003522342a19c68870100000c290000406bd5a3e3570843400008028c400400234b112fba065510008000d41001000ea941eac196348c0010003504000100eab460b0658d070000080d4200000187f41dcb09ab2640000007504100001e5299c5112e5b10400000b81040000eb04c5863b194a900000035041000032a1423310d8d190200000d41000040f48ca7b9071a24c0008003504000103d98b42a19c68870000800c29001000d52a1c3e66c841c0020003504100000c1d3e40d4d8d0d0200000d420000018532359ab55826800000075040040002bce62b844cd0b0004000)
(.branch 16
(.leaf 122 0xc29040000475e1d9ac6c842c10000030a4004002e33f52895b08a90020000c290000402ae16673ba1948c00004035080000063252e1ea8570a90000001d410010003db014cae36271800100028c4000100a614e1fd6305230000100d42000001af86559885e164c0000007504004003c153948666ad230004000a31000040f92843a357195240000402e040001004cab84760eed490000080a320000018772147ab89822c000000b5280040074e1f9a9ae344230080004b81040000ea6019acd93348c08000028c410000147ebe31d5885614000000d4100004054380cf311aa61c00002030a40040011d7c0ce95b210b0008000)
(.leaf 122 0xd49001040f528f4a0f65848c0082003508000006f2434287168c930000001d49041000acf710a3d98262c40100035241001004f72ae755968130800800d41001000132bc87a50f94340400003504004003e8807cb225cd070004000b81000040f2e4c621996341c00002035080000069c8e7430a78c8b0000001d41000040ea84f09a3b5943800080035041000003371aa2f0c41d20200000d41000040501ecfc299634940000202e04000101687c743065cd0b0000080a32000001ae03957de90222c000000a8c40040002f94c5f8eb21230008000d49040040f660ee88ba5a10c2001002e04004003e3131307cd8d230004000))))
(.branch 32
(.branch 16
(.leaf 122 0xa31040000538da885eac150c2000002e040001002dd16343c58d130000080d410010001ea95827c13344c00100028c4100003b4b6829b1865490800000d41001000419944d8f12a64c00100028c4100000ae1519e8ec65230400000d41000040d12a1d2c196342c0000203504004000c43386d60fad510004000d410010000e9711d4c4a06a800100030a40040006915ecfd5b21070008000d41001000eae41c2c896344c0010003508000005d2705e6114ac870000001d41000040a88e5eac43a348c0000202e04000103b05ad453e6898b0000080d41001000d02ecd0199eb42c00100028c4000101563632f99b05230000100)
(.leaf 122 0xd41040000cac0c8c1c3634640800003504000102fc99f442f3114a0000080d410400000f2b0879907c41c40000035040040004a6262e4c3c88b0040000c290010007d2a44e21d4b530008000352810000661775632ba640b0800008b810000400d1b3074f19c44c0000202e0400400066f152d22789a30004000d490400408f07d4a6898261c2002002e0410000166cf131f45898b0200000d41000040eac40eac436348c00002028c40040029f10cce72b21130008000d49041000ac4d94aa165a02c2080003504004002948072bc0e8d130004000d4104000018f8bd75ad102aa0000003504100002f3a358215c68a98000000))
(.branch 16
(.leaf 122 0xd41000040d604c8e47d2b41c00002030a40040023d5f062b3029870008000b810010005a03c5c7892a62c0010002e04004000e8bb0707cdcd230004000d41001000362dd82c192b41c001000350410000116f03eee24a9930200000d41000040531ec5d611eb52400002035040040021e1316760ead130004000d41040000f429ac70b0194b20000003508000005c40a8361d5cc990000001d49001040d12b60ccd04350c0080803504004003731073b18d8d070004000d4a040001ee8c5caa170a09440000828c410000023f6b1c753408b1000000a3104000085bdc59aae8862c1000003524004102c4b3f419a82d150020800)
(.branch 16
(.leaf 122 0xd4a000041ad423dde165848c00008235040040016a6073b3c5cd070004000d490400408ce5f594465841c2001003504004003d4a112c670cd620004000b81000040cbf40e8c432b50c0000203504100003271198511ba50d0400000d49040040d529c4ac8d2b4384008003508000007527b0a7814ac930000001d4100004012d4f99ce1a341c0000202e0800000662707150a7ac870000001d4100004032e4273d917341c00002035040001037b1033b18d8d070000080d410010000b14e0b9912b41c00100030a40001013de6f2c158650d0000200d41040000578dd8a4690b41c4000002e04000103aa7066b2268d430000080)
(.leaf 122 0xd49040040d5293ba2c658495000100350400010321117ab3058d0b0000080a31000040561ef111ea0b41c00004028c40040016be111def3210b0008000a310010005f59033ac6c844c00200030a4004000cc2d62695b050b0008000d4200000187a39d0f0f5322c00000435080000065052d006a6ac8d0000001d4a040001ce8916b4c69908c20000230a40040004abd7cfce321070008000d41000040112d602f91ab46400002035041000032151ef095c65150400000d420000017102a0d475ab2640000006e0410000160c8b31f45898b0200000d41001000ecaa746263185500010003504100001c4291be3658d0d0200000))))))
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xc290000402b75a3b056194340000803504004003a35478310ead0b0004000d42000001e6c01aaf056324c00000068c41000022f950e3d2865234000000d41040000aff7310853a263408000028c40040015c64aff733210b0008000b8104000059b22cd01be270c08000030a4004002b9d9e2457029870008000a310010008afcfca4381951400400035040040004cab84660ded070004000c290010005599017f4ac844c0020003504000103c2b077b18d8d680000080d41040000faa90f0c437343408000028c4004000c4b3a2695865490008000b810010004e0647d4892a61c0010003504100000fcac64314d8d0d0200000)
(.leaf 122 0xd4100004041b244b3916268c00002035040040034bca1984e5688d0100000d4104000054e83cbc671a21c40000030a4000100f424636f5b05230000100d4100100010e5de8f836348c00100030a410000356a111cfab210b0400000d41000040ee8650a8196268c000020350400400053ea8c343468870020000d4100100039ba143419e26940010003508000006bf0152e21785930000001d41001000d0d815698cea24c04000028c4100000e8f21604ec68c91000000d41040000ead41c2c893344c0800003508000005d4721e6814ac870000001b8100100053e60ebc196268c0010003504100003e053300c6d8d0d0200000))
(.branch 16
(.leaf 122 0xd410400000bfc5cac89635440800003508000005d27ca87c168c870000001d41000040ca845eac436342c00002035040040005c6423f646ad070004000a310400001a2b797f385844c1000003508000006b110eaa30685870000001a31001000647ca515680a62c0020003504100003332a10958589870200000b810400007062bd0119626340800003504100002b43912e81c650b0400000c29000040af4688bd4c4261c00004035040040035e5c4c213b888b0040000d41001000731e15c819ea72400100030a41000015dc6f19ae0650d0800000d49040040d5afe6a446c841c2001003504000100cd5af405f388870000400)
(.branch 16
(.leaf 122 0xd410010004f0bc538896261c0010003504100000ab38c6b10d8d130200000d4104000073f395683c222b20000003528100006cf83ca94e264130800008d4104000028759c031b6343408000030a4004002a191f639a865230008000b810400005acd44219fe342c080000350400010066af944219d1070000400d4100100050ba3d27096261c00100028c400400233aa167d1141c30008000d41001000cbd0c882632b4340010003508000007188b164687ac8b0000001d41001000af9c81bce822748001000350400400168ccf41c27a9870004000d41000040ee8650c8196268c0000203508000005f27052c1958c870000001)
(.leaf 122 0xd41001000f310254d0cab21c0100002e041000017da330074cad0d0200000d41040000468707b8896261c08000030a41000016877164bdb21070400000a310400002be5f39446194942000003504004003aa0e72b0658d230004000c29001000099da1bec6c844c00200030a40001023b81e2d5a029870000100d410400005c885cac5333584080000350410000191ea986565298e0400000d41040000afcd940857e22650000003524100103bd569583e161232000400b810400005bf0f521996342c0800003504000103294f743064ad070000080d41040000eb405ce29d6352408000035041000019fa052ac0ca9930200000))))
(.branch 32
(.branch 16
(.leaf 122 0xb8100004053fd8521996342c0000203504004000ac1760b064ad070004000c290010009d207597c61950c00200035080000073a1942533a858e0000002d49040040f12ace04583344c4002003528100007e2a56331284c8b1000010d41040000131b889d916343408000035041000032e1162b18d8d0b0200000d4100004041b244fa112a61c00002035040040033fdd84210ca98b0004000d420000017283e048695321c000004350800000652527830a6ac8d0000001d41040000539ac6e0d96343408000035040040002717836b1be5250100000c2a000001c650a88fdc1a21c000000b524100101ea3aced51988230801000)
(.leaf 122 0xd41040000ea9c1eac196350c0800003504100003d10acc051b888d2000000d42000001ac2e54b321a161c0000006e041000007ca670b344ad430200000d41040000d42f1e0cf86b4388000003504004001dff086a10ca9870004000b81040000444d4c01d3a343408000035041000014c2e74b0658d0b0200000a310400002b71a897c71942c100000350410000116e612f384a98b0200000d41001000ae72be117a1a2380400003504100001119cb8036589a90200000d41040000aff270b11c2274808000028c410000232ad1a7d1961130400000d41001000161688f9112a62c00100030a40040002f4ea67d1961130008000))
(.branch 16
(.leaf 122 0xc29000040560708fab8c141c00004035040040013ba1785f1c05260008000d410400002a04f035992b4340800003504000101c489947066ad070000080d41000040d28458ec1d6341c00002028c8000005cdc85f60ed88a90000002d41001000d122e50199eb41c00100035080000075e80b1c23765070000010d410000404c526603192a63400002028c4004000c49d986ae3050b0008000a310400008e91908b4b4a61c100000352410400354a4ee8b1961254020000b82000001788910d475eb24c0000006e0400010344b874f0658d0b0000080d49001040978ad688c65a08c0041003504100002b3d9e2a18e89870200000)
(.branch 16
(.leaf 122 0xd410010000f99150b0f5a22c01000030a41000002f51b1fce321130400000d4100004028443eb9916342c00002028c8000007425ae30ba388990000002b810400000a65c8933b594981000003504000100ae2e60b0658d130000080d410000408cdc570843aa61c00002030a8000006bd170ae33885870000002d41040000ca03deac192b42c08000028c40040016e65d1c773210b0008000d410400001aa70b0e037441c080000350410000343e856219b888b8000000d41000040f084c5d9836344c00002030a40001002b1567e8eb210b0000100c290400002ec5a7b44619494200000350400400214b316760ead130004000)
(.leaf 122 0xd4100100064788e15422a7180010003524100103bd569591e421432000400d41000040ee0650c8192a70c0000203504100001e154f48c678d070200000d42000001d4941fac29e321c00000075080000073bc5311424e5870000001d41040000e8151de3196341c0800003504004000dcbf703064ad070004000d41000040f920cdd6321c4a800002030a4100002ef0f4ea11888b12000000c29001000f32a589676c141c00200028c4100000c4b695d0e065250800000d410000400b9d19b489e354400002030a40001032953064af161070000100b810400005b8d19a459e350c08000035080000065257682c26ac870000001)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xd41040000478b8d8c636342c08000035041000002b4c643c268d130200000d49040040135f9566b8e202c4000203524004103c6abd603d981230010400a31000040284de67bba1950c00004028c400010034a53dee2c65190000100d41001000ee1710c819aa6c40010002e04000101683fd4b064ad0b0000080d41040000e88d18ac436344c0800003504004003d21173b18cad430004000d49001040d47b13cb96e202c0080203504004003eaa113b3c5cd0b0004000d42000001a702d0b844a321c0000042e04000103a8363631ccad430000080b81040000330ac1f583a34540800003528004006c3b856762a0c8b0020008)
(.leaf 122 0xd410400005c8d1e2459635240800002e04004003e8c9542064a98b0004000d410010001af7110b036261c0010003504000100b1d852ac64e9e10000080a3100004054cfde0f4a4341c0000402e04000100ceb5983066ad0b0000080d41000040ab45c5658ce141c00040028c8000007525c587ae3088b0000002d41001000c8847eac436342c0010002e04100003a9807cb364ad0d0200000d41001000e8d41e8e032b50c0010002e040001002d9467f2258d130000080a31001000ee508893541168c0020002e04000100adc6a086658d0b0000080c290400001aaf5c3f38c842c10000030a4100000cc2d62695b050b0400000))
(.branch 16
(.leaf 122 0xd410010007c8aa0f0637a68c0010003504000103dca33c610cad070000080d41040000ead41c24693341c0800003504000100a994a08665cd070000080b8200000185501ccb89ab24c00000070a40040016947d64bd8650b0008000d4a000041b307a3bca8d104c0000822e28004007417aae785b280b0020002d420000018472be01a97323400000068c40001015873f847e82d070000100c29040000731eabd5762234480000030a4004000ac3f8eeb1b050d0010000d49001040cd2be5c4470850c0082003504004001cf50371c26ad130004000d410000405e8908b8437341c00002030a40001030951ac3f6405070000100)
(.branch 16
(.leaf 122 0xd410000402fa831bec3185480000202e04100002c6bfc2115b85070800000d410000409ee0b081475a24c00040035040001014a731af6458d430000080d410400004f778c1053626340800003504100003315850a38789870200000d41040000a63013eb591a23500000035041000011e3616560f8d190200000b81001000132a650c89bb50c0010003508000007154877b194ac8b0000001d410010000b546b9b86e141c020000352800010631ed6a231e440b0000208d42000001a77310b9a0a321c00000228c4100003c0b6959ae065450800000d41040000e804ccb1d3635880800003504100003795074b384ad070200000)
(.leaf 122 0xd41000040a446b3a17ce224c0004003528100005dd8fa2052a0c8d2000008d42000001c78298ac656321c0000007504100003b05d580364a9a90200000c2a000001782dcaa6f82161c000000b5041000033b4050a23789870200000a31040000f0acc53ab85842c1000003504004001422f1a660d8d230004000d4100100055c244fe11aa61c0010003504100003d6b03ee819b1072000000d4a0010017a7b7ac5088162c0040023504100001d80a1b9424a98d0200000d41040000ee1a8194e5106c80800003504004003e46b3406658d070004000d42000001d7a00c658d2941c000004352800010741ed89a2e3440b0000208))))
(.branch 32
(.branch 16
(.leaf 122 0xa310400004f098d7dcb0148c10000028c4004003e82a7642d344620010000d41001000c788acf0675a22c0200003504100003ab08d2b0758d430200000b81000040392e1cdc196348c0000202e04000101683c2331cdcd230000080d420000018423dcc2a97b2c4000000750400400288cc5420fe688b0100000d49040040bf299dec4a0b42c4008003504100003c0ab3856668d0d0200000b810010002be0f421996348c0010002e0400400339c9432064a9c30004000a31040000ed2985e0c7194a42000003528004006e3e4628f520c8b0020010c2a000001ac9910ff561a21c000000b504004001de0ad3e064a98b0004000)
(.leaf 122 0xd41000040983e2b9d415a22c00080028c4000100a013fa7d1d65230000100d410000405e8984319f7342c00002028c4004001ef642b0d5205a90008000d41040000dd2a3d2c196341c0800003504000100a81460b066ad070000080d41000040f9214cee032b42c000020350410000354802ece1b850b0400000a31000040660d053d694a68c0000403508000006c2727431968c870000001c29040000280fab97471942c1000002e04000100a03677be64ad430000080d410000404e160df8192a61c000020350400010064abd4181d310b0000800d42000001d4901e4b892b22c00000075040040014c78373067ad430004000))
(.branch 16
(.leaf 122 0xc29000040f32ae5c19843524000100350410000146cd981166a9a90200000d4104000014acef06079c41c0800003508000006988f62b0a4cc870000001d410000408cebd50b095a21c0001003524104003d18aba39d14c430840000a320000019897445f58d022c000000b504000100f9507bb14ccd680000080a31000040530660dbd8c150c0000403528100005c3eef550a08c8b1000001d4a04000170eb604858132344000043504000103505c5eaf83888b0001000d420000018c9150dea61c32800000070a8000006b2789f7d6260e80000020b81000040e81c1cae99a350c0000203504100000ccab06094ded0d0200000)
(.branch 16
(.leaf 122 0xb810400002a655903532b43408000035040040014231ba760d8d430004000d410010001646b83d11aa61c0010003504000100bca7a58f4c614c0000080d410400006ac244c39b6349408000035040001015301f307cead130000080d4100004040ce6ccc736344c00002035041000011cef14e224e9870200000d410010005c0f1e2e996343400100035041000007a9c2c680bd10b0200000d4100004040cf5ccc73ab44c000020350400010110f8b343c589930000080d4a001001d0dea5ce881322c0080023504004003e480b3c60d8d0b0004000d41040000eb055c2cd92b5240800003504004003eb1310867d8d0b0004000)
(.leaf 122 0xa310000404efc7c718a215140000403508000005f244428f958c870000001b810000408bfc0e8c43ab50c00002028c4004001d98af845e909870008000d4200000194901aab09ab21c00000068c4000100a190fa7d1d65230000100c2a000001af7017b0dca161c000000ae041000013a24c2911e65430800000d41000040ce89d0a87d1a21c00080028c4000100a1d0fa3b34650b0000100b810000404ee67e1489e261c00002028c4004000ae17ce611d65250010000b81001000ee0c50a819aa70c0010003504004001182f14e224c9870004000d4100100045e9443ce12a61c0010003504004001ce0a975066a9a90004000))))))))
(.branch 640
(.branch 320
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xd410400001f2e5c0cd92b4340800003504100003aa707ee0658d070200000d410000405719e900cd3b41c0000203504004000add070b064ad490004000c290400003e3a9dc1390232440000028c8000006b5c4231d2a85930000002b81001000cbf21ccc196348c0010003504000100a9d3f80665cd0d0000080b81001000ee1d9708192a64c0010003504000101381c14f226a9870000080d41040000eb102cccd96352808000035041000011fc6763c0d8d0b0200000d41000040cff74428e12a62c0000202e040040003377581e24a9930004000b81040000d52ec4219be341c08000028c4100003c4b3346ae065510400000)
(.leaf 122 0xd41001000f852a301571a23404000030a4004003a153971b1865450010000d41001000fa54c521992b41c0010003528004005c37a8371504c8b0020010c29000040cd2b443e570842c0000402e04000101683c2331cfad430000080d410400000f765408d96272408000035040040011f9c1af22589b10004000b810010005a0ecdd0737348c0010003528100005e372a3f0a44c8e1000008d49040040987a9d8546ca02c2001003528000106bf82d196ac44130000208d41000040f1d0b0e156e22340008003504100003ac547430658d070200000d41040000dcaeec10636342c0800002e040040032053f306658d230004000))
(.branch 16
(.leaf 122 0xd410010000f97d4c889626c4001000352800010741e9775463280b0000404d41001000338ce1b583eb5440010002e08000005e2605341d5cca30000001b81000040ea0258ac19ab50c00002035080000061a8873e0a5cc870000001d4a001001b8f915c1c48322c00800430a4004003a95074cb9b21430008000d4200000174983aa87d1321c0000022e04004000f833064a0eed430004000d41001000372fd82c192b41c00100035080000075267613e84ac870000001d41000040caf078c1996345400002035080000069e0b0ac6168c930000001a310010000b55889ec71941c00200035041000032a1182f19c650b0400000)
(.branch 16
(.leaf 122 0xd410400005718c4e19b2b43408000028c41000022ece06fce561230400000d41040000332af901d3634340800002e04100002b11a84054fc9870200000b810010004457bd00f9e268c00100030a41000023b991ed5a029870400000d41000040ea5419c7092b44c00002035040001017160b0e644cd0b0000080a31000040880dce9bc75948c00004035040001002ad1e268ed65260000100d41040000ea543525892b50c08000030a4000100bcaf15d7e085070000100d41040000ec1794a299626c40800002e04004000b9de542064a98b0004000d410400005cdc1e8c533b5840800003504000100a194bc06658d070000080)
(.leaf 122 0xd41001000b9cfd40a56c22380200002e04000101c4af18d2268d070000080d42000001d61fda0d092b22c0000006e04000100ad9077f0658d230000080d410400001eaf5c2ce93341c0800003504004003b819435064a9a50004000d41040000ca7439a5892b41c08000028c4100000bdda83615445c90400000d49041000afcd94aa061a22c41000035080000067243c106a5ec950000001d410010004c563d98c1e261c00100030a4004002e4b8d1f763210b0008000d4a001001f28ce6a5389908c02000128c8000005d88f0b6ae4408b0000002d490400408c86acd5084261c2001003504000103a949633064ad510000080))))
(.branch 32
(.branch 16
(.leaf 122 0xa31000040312747da88e146400004035040040007aa330478dcd070004000d42000001d283d8ac295321c000002350410000064af2c59dc650e8000000b810400001d2ef1a5896344c08000028c8000006c78a1bfc2b88990000002a310010009f2a0d99cec150c0020003528000107d8347aaa6328230000420a310400003d29bbb446194942000002e040040032053f30664ad430004000d41000040ef1a8d18196261c00002035040001013949178c64a9870000080d41000040ec52560299326340000202e04004000b9dc432065c9a30004000d410010004cd03d2709a261c00100028c4000103c49d3f616385290000100)
(.leaf 122 0xb810000405a70f521992b42c0000203504004002305af66307a98b0004000d4100004032ad7901e3e352400002028c4000103e45ba708ec21610000100d49001040f32b60ccd04350c008080350410000173707491a68d070200000b810400005ccb9c0c536341c08000028c80000061f73426b1868930000002d4100100045fb07d889626c40010003504100001ab39130c6d8d450200000b81040000d67447c1992b41c08000030a4100002a8c6f642e865238000000a31040000f9286c718ac14641000003504100003c4ab18d6668d0d0200000a3104000072e2671d694261c1000003528004006e51fc2837a058b0010008))
(.branch 16
(.leaf 122 0xd420000017d42ae1845632a40000007504004003e66c43206589b10004000a31000040f508cef83b194c40000403504100001d8091be464a98d0200000c2a0000018552c59ac69821c000000ae040001007aa4c0d306ed0b0000080d4904004057783cac1d2b4384008003504000103d6c1430a64c9c50000080d41040000ee0270b5192a74408000030a41000017940f64b9e65070400000a310000403d28c6ba871946400004030a4004000295474fb9b210b0008000d410010008b955ccc19ab48c00100030a4004000ad4397eb18650d0010000a31000040302ce617b81942c0000402e040001002c56703e64ad0b0000080)
(.branch 16
(.leaf 122 0xd41040000199b6070f0f441c0800003504004000ab30fab10d8d430004000d4100100011d9950b0eea22c0400003504100000ad3e74310d8d0b0200000d41040000e8054b9a57194a8100000350400010056b7a44219f1070000400d41001000d7a858ec632b41c00100030a40001027c9d10ef6321070000100d4100100067f88e15422a7180010003504000100ba1e40d067898d0000080d420000016552879a052b21c0000007504100002c481636f5b852a0400000b810000402a61dea3993348c0000203528000106ef1fc2837b050b0000208d41001000f8d0a0e1571a23404000028c4004002321af8e52909a30008000)
(.leaf 122 0xd490410002b7ae5d4171841c2080002e041000011ff51a074e8d0b0200000d49001040f355988cd02348c0100802e04100001660f131e2d89930200000d4100100016445f0f03ab41c00100035040040013319b07c0d89870004000d410400004fe70520e96261c08000030a4100003588b064b99610b0400000d410400005eeec4231b6345408000028c4000100c4ab835f9865130000100a32000001cfc3c4d6061a264000000b50400010222e90e6f0d61320000080d410400001dba88d15362718080000350800000699ca7430b44c870000008d42000001949cd71c45ab2640000007508000007523ba221f44c870000008)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 122 0xd41001000cef0a1d1037a64c00100035040040035ea323f18cad070004000a31001000ed2a60634f5946400200035041000014a3162b1a52d071000000d410400009c8d509846ea21c40000035041000014c6e1676458d0b0200000d42000001c6f31a0f856322c0000006e04000103a35176310ccd230000080b810000402865ee01996342c0000202e0410000344803716258d0b0200000d41000040faac0fac436341c0000203504004000ea2313c60dcd0b0004000d4200000187239c0c29eb22c0000006e040001002c57733e64ad430000080d410000405b98c5d191eb4a400002028c4004000c4b31668e865510008000)
(.leaf 122 0xd420000016652179c652b22c00000075080000077a63e2a7844c870000008d42000001ce50179085e961c0000007504000103b2191f294ca9a60000080d41040000eae119e0e96341c0800003528100005c377a105620c8d1000010d41001000ec86b525096262c00100035280001074aff9ad2a264230000220d41040000530ac8f853634340800002e04004000a1f3b086668d430004000d41040000d3902b9d06e221c8000002e04004000cc3d8331cead130004000b81040000e8e51eac436348c08000030a4100000cd7a62755888c91000000d42000001b89d02a1c5e321c00000070a40040002c6466eafb210b0008000))
(.branch 16
(.leaf 125 0xd41200208015e6321f1ac69180020806a09001040f5b3110ae8227180020203504820800323dc605ac1131c04100003524100103e4ac0fb3c57146100200014620020011e0d033a9a94d180040000d49040040f2b0b7b5385a04c2002000519000000d84bc84e357113200000042e041000017231a2314ced4302000001464000003993221af8c344980000010a310000402805ab9f475942c00004006a1000000ee480d6684b192600000022e041000014a763c306d8d0702000001a92080081f24dcbe56088a288008000a310400004f8bf586071951820000006a082000015f88ce1a9b1a9204000003504100003e74a9c055ca88d8000000)
(.branch 16
(.leaf 125 0xd41408400013a4c0a22358c581020005189040040509dc39a575842c100080350502000096b3829bcc503540400005a824104001702bf8e7658d0d0280000d4140840013864d5f222e8c581020006149041000ad284473eb9842c12000030a50000209b3d1d4cc28195400008037028108001305897c286b18d0204000d412082000a99f885cc3568582020005c0904004017f5a88e113342c0801003505000800d7cc4f0fa38111c0100005a824104003b85c056aa541b20208000a312002081f35088e6f590a180042006a09041000eac01caf036342c0a000028c5000800c7b3065a8440b320010009a8240041007a6422e705cd0b0004100)
(.leaf 125 0xd4120020807559837b82c68380020806a0b0400806a9021f487f443408002028c4820020558ad2b0e66421a0800401a824004100d6c2c2752889c60008080b81208008011ddeb0b82c68581001006a090400402ab4263f3b184381000203505000020ef572e0631b1a1a0000141a8281080002c5c217446b18b0204000b81608010016c5c14be3d88981000405c0904100046774f18592a6340880002e05000020c7b808d5c1d632600001034628004005f475066b1421930008004b812080081d4c8be01b2568681002006a0a001001790b0548896168c0400007505000800d738446dec88b4c0010005a8281000059a341ee4228c871000010))))
(.branch 32
(.branch 16
(.leaf 125 0xa31208200019f95d2f88a0c982100006a09041000112d60ecd1ab4640880002e05020000c6ab470e0ad630e0400003a82400410058b760bf84ad070004100c2940020039d40a16fd042c380040016a090410002bfb590c4d3341c08800035058008402a78135383d621600081018524004100a95405fae661230008080b814084001d62c1f602b58e181020006a09040040eac246b9c16342c08004035458e00001dee8eaf5c508469400001a9241041004bf28ed45e680b0822000d4140020034ff20ab381664380100086a0a001001678c859a032a61c001000b505800840057a644de58ca4c001020146241040032313b30959610d0820000)
(.leaf 125 0xd5a2380001f552b9a0341685e8000005c0b040080a5270b0e03f442c0800202e0482002028c1c2c3c5b13460401001852410400264bd0e7b19610b2008000d41200208014cae33b06568980400406a0a04200015b5382a11ac61c0810003504820020284f730cec15a1c0800401a92800410459bab9f2e1680b0020220d41208008057c852ee71c08d02000406a090410000ce6540a89626a40880003505000020cd5f0b9e0aba30e0000103a82810000731e850ce4589870200002d4140840011ead1a0f0b58c581020006a0a000041b08c47bd83a341c0000223505020000c66fe813b8cd4160400005a8241001015f090f6b1b811a0400080))
(.branch 16
(.leaf 125 0xa312002081d9aca816b204d180042006a4a041001667c87b8882a638401000b505020000c79322cea0d4b160800003a824100100231760bf858d070200100d4140000839d12237886f4c380000416a09001040eb0318a45963584001200350480082064290ec70895a160200101702800400599bfb8540cc98b0004004a3120820011129e97072b09282080006a09041000f4ea1388471a21c4400003504800820389506fc0cb1a0e0008801a824104001d06052adc4a9930208000d414002003194e844ac358c38002000ea0b00108098545d0317ec41c00102035048200202946c0dec1b1a270000101a824100100a83306f624ad430400080)
(.branch 16
(.leaf 125 0xd412082001ec2055230b264390400006a09041000ca95d88c7d6341c090000350482080009faccc7a8b1a1b0008001a828000106307a35ea456a290000082b814002003594cc42207e8c98002000dc0b040080e995a0b0177448c080020350482002065c58c660cb1a2a0404001a82c004201162b97c21dd10b0004080d414002002cf1ba1604758c98002000dc0a000041af9508ca11f462c00002070a482080005798f53a0b1a1c10800014624104003ba58995ca2218b0440000d412002080819e887bc3568580020806a0a0420008cd0152705ac62c0810002e0580084074ca13580bba2460008101a82c10020214b3f4721eb1070200080)
(.leaf 125 0xd4140800030ddf875ac1384388000086a0b00108059d225f017ec42c00102035048200202a456218c6d1a0e040020170241001033e1f22c57589a60400400d412082001dcc0234e1254c981400006a09040040eb0b9d2c196342c0808002e048200202c66ae0629f1a160400401a82410400042b1623945ed610208000b8160801001dab406323e88381000406a090410005771bb82c71a235040000350502100004f5888f01ba3260408001a828100007335988440fb1870200001b816002100ab060d4c0fe89180020405189041000ec9815d744a862c1040003505000020fd5c217ba28431c0000203a8241001023fc9d06565098e0400080))))))
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 125 0xb8120020801d2fa8111344e18002100614a042000678aa03f598261c10200028c48208006b1381e7f4342160840001a824104003c0ab9c5ce065168080000b812082000a5f84c591776a181200006a090400401374e9058d6341c0801003505020000e66a328811f630e0400003a828100005c2211efc0ea9930200002b812080080b1f05998a6668581001006a090400405ad8770c433b43480002035048200202f8c06eae095a920400201a824104003dc644c211ba88d2080000a312080081113c697572b08982001006a09001040faa81cecf17342c04002035050210004743237a42fa31a0408001a824004103a21662310cad250004200)
(.leaf 125 0xd412002081951e1f7b1ac68980020806a0a0400018ee2507f115a81c080000b504820800156a0e173099a160410001a8241001032e547431a58d0b0200100d412080080e1c8fa3e12c68382000406a0a000041cec68f1c436261c000020a8c482002027f1faca232c21a08004018524004103a953064d5e6107000a000d414080003a1bd3a1c0bd6438800000ea0904004052fc0fa4696341c08010035248208200af5eb4463710161040101a824100103a39112ba258d310200100c294080002efe70895d0a0c58200008614904100054f92b2f4b9842c101000350482080017fc40ed62a83340840001a824004103ac40663834ad510004100))
(.branch 16
(.leaf 125 0xb814080003709dc20387e68981000046a0a040001ce8708bc456162c10000068c5000020fc1686bad4688520000209a824100100447bba622d8d310200800d41208200016a8b81912568390020006a09041000ee1116a889aa62c09000035048200202b8422564695a0e04008018524100100d4a3c2f074ad1a1000080b816080100b339ca282fd88681000406a09040040ea825caf096342c0800403505021000078be42888d631a0408001a82c00420023d58c1c1eb1070004080d41200208159d0f17ac264c380020806a0a042000398501aa03ec6c40810003505000800d653305811fa30e0008003a8241001033949f87560a98e0400080)
(.branch 16
(.leaf 125 0xb8140800035fce6210a7c4c381000026a0a04200059de222455ec63408100028c480082057315f08bd2130e0010401a828004006615a340e7751870004008d4160801008b1e0d790f588581000406a090410002a855c2e0f3342c0820003505020000b347435981b1316040000570281000059bbc58580ad18b0200008d4140020039cad11cfc254c58002001614a000041ad0dc8b9d90141c0000423505000800b3704749c1b13460008005a824104000ab1306e7058d070208000b8140000835e2e03918344c580000426a090410003a84c43d893341c082000350482080078157301aca5a1b0080001a82c004201aa4687c21dd10b0004080)
(.leaf 125 0xd41408400099148ab406e8c38102000614b040080abc0607f4a1941c1000403524820820077eab44638d0161044001a824004103bb98529c2589870004800d4120820011fad1808d354c381100005c090010404ed73e1c89a261c00108035048208007a622e063ed1a0e0440001702c1002003a5464721dd1070200080d414000082e1d42bf8cac6438000200ea49041040b127a3a3d8c848c21010035048008207a1d09c5a08d10e0042001a8240041005e53844636ad150004100d414080003b916b118c67683810000451890010402bf59ca359034c400220035048200202947cc160db1a1b0000101a8280040073e2510f234a9870004002))))
(.branch 32
(.branch 16
(.leaf 125 0xa314080002ead068a11502d484000016a09001040444e342e71ab44c0010403505020000d62310dc60f93160400005a828100007189c18faa5218e0400001d4120020802c88be1f1b568380020806a0a040001c686843c8d3a61c080000b50482080015e26271a9b1a1a048000146241001014f988efd6305430402000d41200208081708966e354c380020805c09041000784fd10acd4a6381080003505020000e76b4449c8f13160400005a828100005dc6c212846518b0200010d414084001d94c2d6046e8f081020005189001040caf2fe823c5843400404028c482002039f2f9d14b302c280008018524100103a95074eae321070400800)
(.leaf 125 0xa312002080f1f27b829484d280080805c0b040080e884657183ac50c08002035048008200b94660cc195a0e0080101a82400410023ec60b985cd0d0004100c2940800032a3852f395908382000045189041000645eb419582a61c10400030a480082067cb445f741130e0011001a824100103d09cac9983d10b4000080d41200208014ea305fc2e68580020806a0a04200035b538a223f47840810003505000800fc8570f8c1b9a0e0008011a828100005dc0f12c4328c872000008c29208008194768f27783283a0000806a0a0400018c26153ca1ac68c08000070a4820020589766e23511a624000101a8240041002ff570b224ad130006000))
(.branch 16
(.leaf 125 0xd4160801005e57c0602ef8a281000406ad11c00005c5dac70b02141d6000003504800820752a8c660cd5a26000a001702810800133d8989156b1c30204000d412082001d5ca315832c68981400006a09040040d604c8847d2b41c08010035048200206ae7e854337110e400200170241040004ab183f645ed0b0220000b81408400099cc4a4d0be8e181020006a09001040ac168cb971e262c0010402e048008207442cc422795a860008801a824100103570052ae1b88871001000d41208008197f4b818d2c68381004005c0a001001cea66211037c62c00100075048208000d54bc12e099a164008001a8241040005dea8c641c68871040000)
(.branch 16
(.leaf 125 0xd41200208148701972e264c380020806a0904100054faf41183a343408400035048200200e8e668ac7d62320400201a928100107b1aa859764c80b1000082d414080002e7368cbe4346459000000ea090410000ac25cafe16342c0820003504820800312f43ecac3532c0900001a824104000a83666be24ad130208000d4120820014a458f7b13468981040006a0a0400014f7245929162724080000a8c48208005732833fac2c20e0820001a82410010056cad01426898d0200200d412080080abdfd8260dc44388008006a090010402a55d90c692b51400104030a5000020ba651d9fa33020e000021185281080023e42a27d2829870408000)
(.leaf 125 0xd412082001d02a6e03b2c68681200006a0a040001cc7b152a117c62c08000068c4800820446a15cfa32c22600104017024104000abd3060fae8d450220000b814084000b37843610bd8c98102000614a001001bd4c3979dec841c0020023505020000bb8cf605c68990e40000118524100102b219422d2c09930400080b8140000839dee1c10e6c4c580000426a0a042000ccd4620b83ec61c08100030a482080045f0744ba30ca26801000185280040065e86a23d28650b0008010c292082001ac445727ccb08382200006a09001040a43e8cb971e262c00104035048008202e25ae13f0d1a160009001a8241001017379d06624ad130400080)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 125 0xd412080081ea5189b3225694c0000405c09001040cbf41ccc196348c00140035048008200995707cc8bda160200101a828108000ab5c05640fd1870204000d412080081d4a331c1b2568681010006a4a001041d05eae7d98e202c008020b0a5000020d686e6bcfc80a0e00002118528004006349d067d2e21870008001d41400008319a3d082cd384380002085189001040f365588252434a40042002e0482080033fe8a8444b13160440001702c004202648974505fb10b0004080d412080081d6a88b2307468381004006a0a001001660e879f032a61c001000b504800820389606fe0cd5a0e0008801a824100100a19070b944ad290200100)
(.leaf 125 0xd414080003583c43718264c58100001614a040001cfc62a3665c862c100000750482080022c683ddc4b1326800800185240041022f47d63b38650b000a000d412082000b5b1887b226685c0020006a0a001001a7f614d8d8a0668001000b505000800fc257080e1b9a0e000801170241040011f36b0317d8d0b0220000d41200208015e6635f82c68580020806a0a001001675e879a032a61c001000b5048208000f543c5ce099a260410001a8241040017a3610b82ced158004000d412002081d40631d833568580030006a4a0410012c7d5192e79a034401000ae048008200addea03c4d130e0008401a8241001004dd1e267458d0d0200100))
(.branch 16
(.leaf 125 0xd41208200016a9d84b12768381200006a090410001ea8f9b9833344c0a0000350482002015f80cd70695a460400201462c10020328c1ae4fa865430400100d412002081ea5307e3c1d28680410005189001040f92ac4e65c0b52400410030a5020000fc8e14b72f8420e08000114624100102a8507f4d5b210b0400200d412002080f8c62216b054cd00020806a0904100053900ebd89ab42c1010002e058008402dce8e8a0bf62160008101a824100100a954743066ad071000080d41208008119f8a1578354c381000806a0a0420008d168d1b85ec61c08100028c48200207896d433180cac21002001a82c100203a05398035eb10d0200080)
(.branch 16
(.leaf 125 0xd41200208066a84a5f13568380020806a0b00108058d025e707ec42c0010203505000800b37e0a59c1b13260008005462c10020220f1ae6f2865430400100a312080081f2519943b886948800080614a00100197e4688f4a1941c002004350502100047eb2b006ad631a0408001a824104001c48037fc26ad070404000d4140840011f43113d9aa2cd02040006a0904100073940dff09ab41c10100035048200206b0568441e8d10f000100146241001008d2f89e71344610800100b8140800031f178c510eb50981000026a090400400bd518c759a345408040030a48200202a19360f351930e0801001702c004201aa1182c05fd1430004080)
(.leaf 125 0xd4120800803d4f406161e886c00004061490410000b73ab97c65842c11000035048200205d0642ce838d10f0000801a824104001623bb3414d8d298004000d412080081951cb1589ac68381004005c090400407479110bcc6a63810010035048208006a456844338d10e2200001a8240041004a5384663dcd0b0004100d4120800809cd47b38ce344388004006a090010401aa9190f837342c0018002e04820800778d0a742cd13920500001a8281000073b5a10c23789870200002d4140000839dad032707c4c380000416a4a001041506a5d9616f2034008020b5048208007d285840ab8d11a4200001a82800010632a954608dd1870000081))))
(.branch 32
(.branch 16
(.leaf 125 0xd412002081d50739d832c68580030006a0a0420004c7662129574634081000350482080074297a00ccd1a1a0600001702c100201a3d59c115eb10d0200080d4120800803551f82318e683a0002006a0a040001af7685308da261c080000b5048208007816b0866c15a350008001a824100103d6c03a443689a30200100d41208008015399d7b12c6a181000805c090010402b741ccc192b50c0011003505000800bbcc427f90959160080003a82410010274b9d582eb11680200400b814000082b19c3998e6c69180000445c0b0010806a9421b087f450c00102028c482080077a142e2a5113a21080001a8281000073068367844e98b0200002)
(.leaf 125 0xd492082081e255cc08b0668984202006a0a040001990283af055c21c80000075048208002a3c7f01a585a1a4200001a8241040016fc0d496258d0b0240000d416080100b8a44ace635889810004051890010404e160ebf590268c0022003505000800e60c4659c8f531600080057028100005d1b888aa47518b0200008d412080080af21cdc332568681008006a090010401ea93e19837342c0200203505000020a7fb075a21993c20000105a82410010034b4a199c571134000080b812080080a6df9a1832c6868100200518a0400018f260cdaa85062c1000013504800820087ab017b8d5a260008201a824104003782bf6219c688b4100000))
(.branch 16
(.leaf 125 0xc294080002ec2b82f572108382000086a0b040080a39503b991f441c08002028c5000020f8caa0ed544431600002094624104003cd93868ae161611080000d41400008319d57a3e0ab8438000200ea09040040ea50f0e1992b43408080035688e00001eb4b830ef80a1670000017024104000af906641ad8d250220000d41408000358cd634787c4c981000016a09001040111af89f116344c02002030a482080054423ecce581a460808001a8241001006972f6741c68872001000d414084001ea784f610b58c98102000518a0000417129833f574882c00004135048208002e059a92f4b1a1605000014628000107b51e94d112218d0000104)
(.branch 16
(.leaf 125 0xd41208008098ecfc06b2c4c681008006a4a040041746a539e173202c400020b5048008200b377445988d10e0041001a8241001013a091aee2589a30200100d41200208017bb331c06568a80800406a0a0400019e9013bb855c21c8000006e05000800e77b508811be30e000800346240041027d533307610d290008400d412002081d0a7380632568680021006a0a001001ac8460b023f461c0010006e05000800e66013e5c1f53260008009a8241040018a7e1e752d298e0440000d414000082f21603fe06c683800004451890010400bd3ab9f465844c00220028c5000800ea8f80bf5c642160010011a828108001564686c217b18b0204000)
(.leaf 125 0xb812002080b7e21b8332c69180022005c0a000041cfc74c0853e262c0000213505020000b88d5f0c2ab191a4000003a828000105f584238f8d8d070000088d5a238000062774a28f032899c000006a09001040d528c4e5e12b42c02020035048200202e347480e999a3280001017028100005636113874ccd250200008d4940820035ff90b340e344708200016a09040040eee71108696261c0808002e04820800323e4780acb131a0440001a82810800056d428280eb1990204000d412080081ac15a110ce344390010006a090410005c8b062f59634340c00003505020000bbfd508c21993160400005a8241040023c2d42211e68872080000)))))))
(.branch 320
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 125 0xd41600210131098bce0fd88380020405189040040f52d9980eb034a4400800350482080078562c473515aa40808001a828000105e53abc7c158c870000401d41200208014be319e33568980030006a090010401a9918ef917342c02002035050210002cd910e22af63520408001702c1002002997224fad65260400100d414084000337d4061abd8c68102000518900104010a763cf586842c00210035048208002b370f560c95a460600001a824100101305832cf85898b0200100d412080081d51b315832c68981010006a09040040ea8d19b8896344c08080028c482080007cd474ba2883260880001a828004007456067be0fad070004008)
(.leaf 125 0xd414002002cdc22f7e06c4c980020016a09041000560cc199832b44e0010003504820800740dacc73099a160410001a824100103aa13d0d6268d0d0202000d41400008330b99a0387d68380000446a0b0400808af0709bcb5945810004035048008202d0562c8c1a5a0e0084001a824104003d4a612b384ad238004000d41200208099acfa38d344d180020806a0a0010017a9884f3a17322c0200006e048200202c47a268c1f1a16040040170241040033e0c5a9a2589930240000d412082000f528197e12c6838202000518a001001b91f317dd8c842c002002350482080039f9528a84d53320600001a828004005d2a613fc84ac8b0100001))
(.branch 16
(.leaf 125 0xa314002002f4ea0a6e50d0c580040026a0a001001776ea11c432a61c001000b5058200404a81637343fa21a0400101a9281040059bf032d424098b1004004b81208008011f5ea0b1346a181001006a09040040d7f813a8671a22e00040035048008202e47ae163495a1600082018524100102f4a3fa83740d291000080d414080003b914bb18c6768381000046a0b0010809f14cd0397ac41c00102028c5000020dcdf1a1f2a4431600002098528000106b5a074fd1c21070000108d414000082f1f48f0686c6838000044614b0400802bd1ab9e5c1948c1000402e05000020f94e67040bad4160000109a8280001066ad23c708dd1870000081)
(.branch 16
(.leaf 125 0xd41400008319f90f47d2b44380010106a0a040001cc1aa100cd3a61c080000b504820020277bbe0846d130e0400801a8280040073a999c408df1870004001d4120820003d32117382e6898104000614904004045be0cbf590264c100020350480082027eb22ff84d130e000a001a8240041016844d78667ad0b0005000d412002081bd4c7960ddc28580410006a090410005c8ac695833b4c600100028c4820020464b5a0cac1530e0800401a828000105d222e2f1944c870000410d412082001d41b315832568981400006a09001040112ae03ce17342c01002035048200202f612257c6b1a260400201a9280041063172361b1e680b0020082)
(.leaf 125 0xc2920820011dc2a1169414c388040005c09041000eb421dc44ba350c08400035048200202748075dc4b13460400201a8241040002b4be376668d150300000d416080100d62b46052ef8868100040614a001001d63e2a3d690861c0020007505000800e62c4781e19530e000800546241001022d90ae5f19610b0400400d414002002cf9541b182e4c980020016a09001040cbfa1ccc896344c001800350482002015320cd78495a260400201a8281080023a19427d2d298e0408000d412002080353231d982e68580200406a0a001001ce888fbc437a61c001000b50480082005cd8f0644b1a160009001a8281000073a9988440df18b0200001))))
(.branch 32
(.branch 16
(.leaf 125 0xc292080080fd1f196ad084c582004006a09040040112ccd19836346600002028c480082057a1ca052e2130e0010401a828108001957894c196b18b0204000d5a23800007272f1bba262919c000006a0904004042c25c0c7d6341c08020035048208007d542f862599a1a050000146241001002d9573fae321130400200d49400208318bbab0d8f340580100416a0a0420008fd646e0d5ac6340810003505000020bcae07ce2195a0e0000111a8240041006aa162bd04ed070004100d4120800803d519c2b066686c0000406a090400401d9b1608d9627140800802e0482002075350cf22c99a8a0400801a828108002be1c08e857d18d0204000)
(.leaf 125 0xa31208008011eb572e8cb0858200200614a0420008ea14a9f4a1162c102000350480082076035a92b4b1316000a001a824100103a156640d64ad0d0201000d4140800039c0d1d7a12f2c58200000ea0900104012afa0af714b42c01080035048208007505acf23499a160500001a824100103443b1af809ad0b2001000a31200208117a7e7308cb09280080806a0a0420006550253305ac62c081000350482002020d9225d38953260400201a828004006b2989ac08fd18b0004001b81400200399804fba06f4c980020026a0904100012ace119837b4640c000035048200202c397660cc9da520404001a828100007531398070fad0b0200010))
(.branch 16
(.leaf 128 0xd5a24704001d9f60a2e28458b3880000d4344700003c0e046e2c56a0b0e00000d43447000019fa5507c0ca9871600000d43447000013e2c14e22589a34600000d412c1042010e5c0eb846b1130280080d41241041007a8be2c7858d070208200b81281001043d9ca4223d898b0200404b8128100106bf99814447d18d0200401d416870000032af41cc8570871600000c29281040063c9d10faa621870440001b81241041032213e3112d8d230210400d4344700000b5e6a5518a62340e00000d43447000007674a422258993c200000d4124104100cf9066ba250d3804044001a828100007437974318f8d0702000081a82400410044ab946639cd0b0041000)
(.branch 16
(.leaf 128 0xd41241041023dcd502e36a9870208200d43447000002e6b83c645d1073200000d41280041043d5c54780ea98b0040082d412410410042b383f746ad190208400d412800410446e15c6e0dc9870005002a3124104103ca989f5ce3210b0420200d422c700003ba0e12ac1d888b6200000d4124104100c49d066eeb81320404400d4124104100227bc2c7858d430208200a3344700001f374f8856109a51c00000d4344700001ce111adca285e22c00000a31280041063c9f506aa505870008201b83447000013f303af10d89a31a00000d5a247001015fa3c6f3040d137000080d4128100105c5aaf47c158c872000401d43447000013331f4760eaa070e00000)
(.leaf 128 0xd4124104103232913bf858d071004100d4128104005de3182e10ca9872004002d4264700003d47066e224ad138600000d4128104007ba1a10cc2d89954004002d412800410469ebe14685cc870080401d4344700000790d441c1e6a130e00000b812410410354b8733a478d0b0210400c29281040059fea83036409a91004002d4344700001c22d5a7c0e898b2600000c29281001063fd206eaa1c1870400401d41241041018fe9502d65098e4004100b812810010546f50a6951a18e0400401d41241041032b0872bf858d0b020a000d4128004105414b8407bead0b0004108c2924104103cb938696250d1a1005000d41241041002e6f223d058d072004100)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 128 0xd41241041003dea81e50468871042000c2968700000fd7b8b0b140cc91600000d4344700001c0605efc5dea610e00000b8b48708001c3ad0bfc208c8b1c20000d4128104006b58ce129c7d1930208001c2a2c70000066bd9cfb1c210b2600000b814410810333dc541a15f18b0204200d41687000017306628b958cb18600000d42647000015feb10e844cd071600000b834470000153b89ab10ccd235200000d4264700001418f740c658d071600000d4124104103aa4066bc258d134004100d5a247040022d5eb0716045933900000d4124104103295074bf84ad0b020a000b8128004106b1908ba347d18b0004401d41680042059d6215f2c6aa0b0004082)
(.leaf 128 0xd4124104103ab8066bc258d134004100d4264700001cca8f4e0658d074600000d4128004106be5c156447d18b0005001a3124104103a3940ebd6561230410400d41687000034562741193a6074600000d41241041002f4e703c24ad150404200a31241041022390ae7d1d610b0410400d416810020433e154560eaa290200082d41241041002f1623bd458d0d8004100b81441081013f808a9a15d1950204800d416870000159006afc13a6078600000c2928100106b9d858ef62c18b0400082d41280041066af95c7055d1870004401c2a2c700001af48a5fce181134600000c2a2c700002a33e15f729810b4600000d412810010468ac643225cd0710000a0))
(.branch 16
(.leaf 128 0xd4124104100448e663e2d8d318004100d412c1042002fd181c646b1190280080d4124104100ab1763312d8d250210100a3344700003d7111f0d2a85b11c00000d41241041002f57223984ad072004100d41241041019fec40ad45898d4004100d41280041053f40c6680ca9930100082b8344700000bf3510aa46898b1a00000d4168100206c66221be47ca0d0200082d41241041025e57223128cd680404800d41281001063f92a1fc8570871001001d41280041053e1e22510ca9a50100082d41281001043bdc409f85898b4000082d4128004104b15894f584a9c30004104d4344700000aa3f82b18ccd075200000d4148108006be8088c237d1930204002)
(.branch 16
(.leaf 128 0xd41241041002276705e24ad150404200d434470000103bfb041958c87b000000d43447000011c2f14e224e9871600000a3344700001cf9523f1a285991c00000d41241041019b0e502e2d89a50210100d41241041002353e347468d250210100d4264700001737170418e8d071600000d412800410442ee80f585e9a30004104d412810010533d895408eb1a90202001d41281001063d59507076a9874000082d49281041045ff272b4668c0b0821001d4344700001d07852e844a9a31600000d41687000021cade8743670871600000d4128104005dfca82cc8651930208008d4128004107311a340f0fa9870040082d43287000004ae62174ed66260e00000)
(.leaf 128 0xd4144108100345a984357b1c50204200d4344700001dfea10cc46898b1600000b8128100106bf9c43a847d18b0200401c2928104006b3d408ef62818b0404002d412410410142311ef626ad070404400c292c104200b4bc06f835712a1008400d4128100106306847ee85d18b0200101d4344700003e1095c0c5d6a0d0e00000d4128004104bbde10c58589a30004104d4128004107ea8b12c6458d0b0006020c29687000035913a302a90e191600000d4328700000cec0b974f5664a0e00000d4344700001622917b80d71073200000a3128104007b9911adca221a30440004a3344700003e61182ad6405c31c00000d414810800532191acc0df1e10204002))))
(.branch 32
(.branch 16
(.leaf 128 0xb834470000141cef40a65898b1a00000d43447000019bc052cc0d898b2600000d434470000057af509e24c9871600000d4128004106355a341c16b1870004401d4124104103ad0877312d8d610210100d412800410446cd43f846a98b0100082b812c10420022d163ccc6b10d0220080d4128104007b128549d0589872004002d416870000173ab114c858c871600000c2b28700002cec15afcd066430e00000d4168700001183762e0a4ac874600000d4124104101f07c382d60a98e2004100d4148108006b2129ace0fd18b0204002d4128004107b81a064c0ea9950080082d41241041002a5672bf858d0b4004100d412810400731dc38054d898d8004004)
(.leaf 128 0xb83447000013f74188a6689871a00000a3128104005f88c1aeaa141930440004d412c1042002e56a679ad61320404100b812410410068abe21744cd430240200d4124104100afc072bc24ad430404400d5948700005e3ed83055a108b3800008b8144108103b21a829156b1c30204200b812410410044b398722ead130220800d41281040063f52149c86b18b0280001d4928104107c173ba2359680b0820820d41241041014d4b947626ad0b0404200d4128004106305857e305c98b0040082c29281040063e5d5a7b16218b0440001c292c104201990d4c2fae0a0b0404100d4124104100295477bf86ad0b0208400d5a24700103ca99ced0668143d000080))
(.branch 16
(.leaf 128 0xb81441081013dc1828356b1c50204800d43447000023a7f58621d6a0d0e00000d414410810064fa9c4357b18d0204200d4344700000293640d3c7ae190e00000b8128100107bc19a3206e89c30200404d416870000344c1e12bf566164600000d4128100107563a109834a9874000082d41281001073a1d5a4e0f898b2000082c292c104201d4bf22caf611291004400d4124104100ab1312f6358d230208200d4344700002e7f04691e4e9871600000d412410410044bba6662d8d318004100d41241041010fe91647858d0b2080080d41280041073b1950707589870004402d414410810133d898c155d1e10204100d4168100205ce6541fc46aa0b0200082)
(.branch 16
(.leaf 128 0xd41281040059c2e43c14d898d0210002d412800410755e2783114ac8d0082001c292800410556ff116aa4218b000a001d4344700003390954705d6a0b0e00000d4264700001f8891b8a64cd0d4600000d422c7000031f2877a11d88875200000d4124104101f2a0f7112ccd610210400b8128104004bc1e162e0d89a30240004d5a28700006be3756429e84235800001d4344700003c6095ad05bca610e00000d414410810056c9884c16b18b0204100d41241041017a3112e6258d134004100b81441081013f809ad217d1a30204400d4128104005dfcc429d06898b2004002d5a24704003cc2e95a7e344233880000d4124104100abc3c6c6358d130208400)
(.leaf 128 0xd4144108100f6fa844155d1c90204100d412c10420210cacc75ad6a0e0410100a3344700002f716238d2a85991c00000d5a28700005cded4310a0858b3800001a31241041013fcd1a6b1c61130410800d412c104201707895ccc6b1130208080d41687000014dc86a61558c8d8600000d4124104100ab03e3072d8d450210400d4128100105ca660ef585ca0b0200104d4148108005d5f2844a0ef1950204002d41281040059f0e43fd45898d0210002d41241041002b0fc2bf058d130208200d4328700000ce2719655d662a0e00000d416870000141676b0f53a6258600000d43447000026e6857705d6a230e00000a3124104100f4b613b828ad490410400))))))
(.branch 160
(.branch 80
(.branch 32
(.branch 16
(.leaf 128 0xd4124104100e49d137ae3812a0404400d4344700002e911f433f20e2a0e00000d4128104004bfd6a640b281ac0404004d4264700001686b347064cd071600000c29281001063e5a347ba6098b0400082b8128104005f9783a214cc9a30240004d5a247040014e31ba706e8d13b004000a312810400695888ffd1c610b0410008d4344700000b13558fa406a4c0e00000d4264700001eeac14f2258d072600000b814410810166c88a9157b1c30204200b8128104005940ce3712d8d070210008d4264700001617b340d0f8d071600000d4128004106b3a11ead04e9870004104d4124104100aa3c63312d8d450210100d416870000161cbc84f558c8e2600000)
(.leaf 128 0xd5a247040035ea3a3f1342d0e7008000d4128104006b119f82d4e898d4004004d5a24700100dca3a30e6c0d0b7000080d43287000022ec622fad566320e00000d412c104201a354cc095eb10d0300080d4344700000f906408c5d6a150e00000c292c1042002ec9ae7d2c610b0404100b814410810166cd881157b18b0204200d4148108006359ac45e0fb1950204002b81241041004ab798322eed430220200d43447000014fe0d4e05d6a0b0e00000d4148108006b21982c08fd1870204008b8128100104be1d83206cc9a30200404c2928100105de6046eb3ac18b0400082d43447000037300549e1d6a130e00000d414410810133d888ca15d1d10204100))
(.branch 16
(.leaf 128 0xd4344700003bc6c54606589871600000d4128104004bfd8c621ad89e10208004b814410810166788b4157b1870204200b814810800732a998408df1870204004d43447000016a731ec21d71073200000d414410810156c18acc16b18b0204100b83447000017788d2d064e9a31a00000d41680042061f57743c0eb1070004090b812410410074b3f0182cad450221000d41280041053f80a64c0d89930080082b83447000017785d08364e9a31a00000d426470000352a072f18cad0b4600000d4128004107d6ca13e844a98b0100082b812410410044b33c182ead150220800d41280041043c5d847434a9c30004104d4128004104d70086f436a9870004104)
(.branch 16
(.leaf 131 0xd43448e080039f2215f8855c0e1c400002e0510420400ce6a50685f470c08108005c0b4080102e63316102fd50381000420d41280041073f0d07a837a9870004104170248208207a9467822599a4a04410003504a0400418d16be1415ac63408040045c0920820819109898f16c68981082000d4128100104bfdd10e544a9a90200104170288210202670135342fa38604088003504904104063fb443161a262d00104006a092082081d10989631ac69181042000d41441081013f59884196b18702048001a825020020f6631a1435b13c20400208350490410401ad5182741e342c82002005c094080082eff019903664d181002020d412c10420207c9f455f30a2a0404100)
(.leaf 131 0xd42650e0000b854a113f0d5c168c00003a824a04104113a2e0bde1ab42c08220828cd123800802e77733c58a0c396008006a1a247040004be142bc456a430e20000d43448e08002dc580f706a5a0ee200001a86891c10007b99541c1d2a6a45a0000350d1638010016dcca210fd883c9000406a1328708001cf61157446ae238604000a33448e0020299dec6c2c10a926804001a86891c0040aa463e3cbad0948380200350d1238200087708df1a2b51487100006a1a24700101c1e63c5c58aa0e0e00400d43448e00202943e4660fbd4461c00801a868a1c2000162fd025e1ab82c38100030aca4380002cc88547eaf110587000016a13287080004f63352c0eae134604000))))
(.branch 32
(.branch 16
(.leaf 131 0xd43450e100027b010d3c2f630ec408001706891c00404fd3f40459a261c680200350d1238008098985879c2c4c38b004006a1a2870000598805efc0eae130e00001d43448e00205727285f88cd40e1c00801a868a1c0001b3e68efc52d08b03800023505a2380081d3130eee09d30ac3001006a09281041046abf7032358d070222020d43448e0020262c06f2f0d54161c00801a868a1c2000564fc14ce1ab88c381000350494082082e2377a3e12c68581041045c1a24704001e82f149424c9c32a80000d43448e080079590be21dad48a1c80001a84cb1c0080853f4b1f03ac41c580020350d12382001a0b023f9c1d5058710000519a247001020ff17ae56328611c00800)
(.leaf 131 0xd43448e002029a83c6e6b0d48c1c01001a84591c1000cfaa6611df44439882000350494082082e2a47b3cc3568381041046a092810410456f4e11886b1870280401d43450e10000b99888306d630e4c08001a86521c20005198295f56c88683820003504940820821e4e21ec4358c68180800ea092810410433dd814c86b193020a001d43448e00202725c68387ad4161c00801a86891c0040f18991ac8f7282c3801003508b2380081d1ce075cc0d883a900080518928104107c6f21a6951a18b0420201d43448e08001d250bee0bad44a1c400018524a0410414fd2255aa93062c110800750494082083595f0f3e8e308702082086a1a28708000c5c0a5560eee310e04000))
(.branch 16
(.leaf 131 0xd43448e002041dd2a8c19ad4261c01001a825a04108117a258ae61ac41c0900283504b4082102ceaa10fc63588381040486a1a24704001193f383c2d6a0d0e20000d41250208208d6f8c17a0f1a1604110414624a041041b1ae27df56c842c108084350d143840006b1d40602b58c6e1020005c1a247040013e3422916689c31a40000a33448e00203be6e70ca5213463801001a824a041041635f055e21ac62c0a0800750d14380002cfd7942206e8c39900000ead128704004e1ead639cc4c0b5804002d43448e08007af00a13849530e2c800014624a041041d7a903dec6c842c1080842e0494082083f05839d9a2c68581110105c1a247040003ff5809544a98b1a40000)
(.branch 16
(.leaf 131 0xd43458e00402b19e35398d54161c00101a86891c1000bce83cac651321dc400002e0d12382000eee04f970654c38d200006a1a24700101072d10f38689871600800c29250208208be631dd636420e0841041a868a1c200074a116260fac62c981000350d123820009f148b2606c4c38b20000519a287080023e81a27d2845c31c08000d41250208208857728ec4d5a160410841466891c100053fd857488e14a8e400003504940820821fe6642c0b58c68121000ea1a28708001915088c386b18b1604000d43448e08003b05f81c8c9d31a5600001706891c0040fa302f25093264ca804003504940820831f0f854e0b58c38120800ea0b487000053c6f11e954608e4600004)
(.leaf 131 0xd43448e0800221c075f98ad4161c40001a86891c10000f9b08da5554698710000350d12382000b4979a1e06b50387200006a1a247001004ca97472358d07b000080a33448e00207788c458ae113463801001a824a04104115bde04561ac61c0882006e0d12380080fd1e61503344e195010006a1a24704003cca97c61658d0de004000d43448e002019dce16d59a844c1c01001a86891c100046f987ace15a82c388000350d1238200014bbd219d27683a9800006a1a247040011be63c31ad6a0d0e20000b83448e00202c3b1a93387628664020014668b1c0080664dc6397a0a81c70004028cd14380002e9eb0855d0c0c58e000086159487080023ca90a5f3621871608000)))))
(.branch 80
(.branch 32
(.branch 16
(.leaf 131 0xa33448e00202bfe0f470580a526804001a86891c00401a47d10c8d7281c380100350d16380101ee29c1e02f5883b1000405c092810410456bf434286b18b0220201d43450e0000bab510f5c1fa30e6400003a824a0410418f87c2a705ac61c08840070ad123800808fa3ba65cc68839a008006a1a2c7002016373f4181fb1075200080b83448e08002cc7985e21b13463500001a86891c10007af15427893262c9a00003504940820822b69117c4358c38104200dc092810410456f7814446b18b0220201d43448e08003fa722eaa1113d035000014668a1c00018f1581b5fc8884c700004350494082082ea190f7c0b58c98141000dc1a24704001066e30716589871a40000)
(.leaf 131 0xd43448e08002c45629f03ae20e6600001a824a0410416bebd413056321c41040075049408208260d03f5fc3d68381044105c1a247040013d2ee4710d89871a80000d43448e08002e751e9634b1a0ea600001a824a041041ed66859745286681208006e0d12380080983b7a0532c4c58d008005c1a247001013fa9985064c9871a01000c2b450e0000bd78845abc10b0e6800003466891c00405356f8d858214a4d004002e0d143840006a7f40602be8d19502000519a24704000fc2c74e4e388611c40000d4125020820fd516258f8b1a160414041a824a04104115bdc85111ac61c0c010070ad14384000a633835fb81703aa04000518928104107c6d21f5ca1a1870410401))
(.branch 16
(.leaf 131 0xd43450e10006655310831be30e2c08001a825a0410816775631087ac41c08802430ad12380081567f8b34f4b0839a00800519a24704003cc118ebaa264611c80000d412502082087fb8b0b02d631a0602003a86891c1000f48ca0ac651321dc400003504940820829fe043660b58c98141000ea1a24704003e46d9c405bd1073280000b83448e00202b311f560c99a46a4040014624a041041d5ae2cde66c842c108088350d14384000a864ee042b58c695020006a09281041044f73887616ac871041001d43448e00206bd4225e7095a17c000101a86891c10005bd7052709e261c9a0000350d123820007e57710386c686f0020006a1a287080013c0e869e17b18b6204000)
(.branch 16
(.leaf 134 0xc2a2d11c20404fe362135644e1c582080350d12c704201416035bc46aa0b4700080c2b2911c2040564e475ee79882c38210030ad128700106b46407ef2ac1875400082d434511c2040132857cc8beb944381200350d144708100525ca12987d18ba204100d4168b1c108010f95a0705bd81c58410030a8b48708005ce50a5fcea220b2608004d4344a1c1001857a3e58d758838388000750d148708005d5f280c386b1873204002c2a2d11c2040d1f22a6fea5082e182080350d144708100567c217986b18b8604100d422ca1c10016645787f308d81cc82001350d1247041005f97843c24ad077008080c2b4511c204033bb415f58a061d90202030a8b2c70420332b91ec630b11a5208400)
(.leaf 134 0xd426521c2001d4c45f0b83eb81c981001350d1447081002c5c347836b187c204100d422ca1c10017379507b908d81cc84000b505a28704004393f582c2d660d4610008d426511c2040364fda0315ab83618108030a8b44708102c7e3056f59c20b4608400d416891c104011789d07857382d18410030ad128700106ceca06fd6641875400082d422d11c204063d88b1f5642839182100350d144708100d7c0852e36b193c204100d426511c2040164c9fbc85ab84d181080350d128704007cc1a14e2258987e004002a3344a1c00410d1f61df58a862d500020b505a2470410159006af216ae138610800d416891c10401a4f585f206b81d18420030a8b68700205c5e02eaf71c2071600104))))
(.branch 48
(.branch 16
(.leaf 134 0xd4344b1c10808cde153de1aa82c5c0020350d144708101ce110af236ae230e04400d4168a1c10017289c2a50d4b81c9840023505a28704005ce0e1674358ca38640004d422c91c1040cbd3c5718c6c41d884040350d144708101ce0f4311adce610e04800d416891c1040e888c7d705ab8561841003509948708006c2a174640fce072604004d4168a1c1001764283ff2a68838984002350994470810045e17ae215ee238604400d4168a1c00418fdca878a05ce1c5800823508b247041006754e1b9c1b1079210100c2a2d21c20017374457bba8882c98200130a8b447081023e0a62fd590a074608200a3344a1c00418f1e0cd958a862c7000243505a24704102755a0fe353a20e2610400)
(.branch 16
(.leaf 137 0xd43461438e0002e7fa20c1b58c399c2000519a3111c70006b7344daf46062c770000350d1250e08208b16285ec8d5c0e1d00803a868c2871c003a2e917c585d187521c000d43461438e0003553a20b16e70687320006a1a30a1c7000aca03a3a0ff462d18700006a1a248e08200d23ab8e45754621c808003508b247041021bf3e2a7852a0752101001a845943820031fabbc08af5306e1080010d416891c10408bd01ddc85ab84e18410006a0b450e0800bbd4835f90d59164c4000830ad12c7042011fab307d640d0754041001a82d14380082215f317e42c645c3002020d4168a1c100172e9d0a7214b81c58400206151688e10200959afaddd384268c10400350d1287001042fdc386b15858e2c02020)
(.leaf 137 0xd4344943820821e5e204ce358c58b20800ea0b5111c700015f990a7e0e982d19c000350d1888e38002a27c78ecd15c1c1dc0001466892870410435bcb8fd15818b1c42001b83462238e0001f37e811b2c4c38de00006a0b5111c70001bc7d5070ee982d19c000350d1250e0820c6aee2a3f0d630e2c820034668928704105aff510e954a18b1c41001d434494382082e750857e2357058710800ea1a24a1c10415476275311ac61c9a08006e0d1250e082087bab019d0d631635040034668c4471c001df8fd02ba109871dc0000d43461438e001ee60234c1b58c399c20006ad13121c700173fc2e850b8162ce230013505a888e3800654463d286acc268ce0001a82d44471c0022e2e15f23566238670000)))
(.branch 16
(.leaf 140 0xd434614471c100d63adef816b193c21c800d434622871c0063a3a06f2355187701c008d434614471c1007359d44e16b18bc21c400d434518471c1025058a66f07c98b2784100d434622471c102cfd9196362818ee01c400c2b4518c71c202c5bb1cfd6161073584100d4344c4471c1011e1e83fd55118e2c8c200d434518471c10045bd7c181bd50733842001a8689287041043f74409986b187164100117068c4471c003bb88d391e589871bc00001a86892870410547e0395c5ba20e0e220011a868a3071c002e81b064e0fd507338400014668c4471c00378397aaae328611dc000014668c4471c001af88d2fba181931dc00001a868c4471c001ca81e373a84e460ee00001a868928704107b15088cc46b18b1682001)
(.branch 16
(.leaf 146 0xc2b45190b1c71c0b11ec7be5d9841cd611c0350d18898c71c7010d5c153e47b30b0ee2180d434519191c71c0191f611307dd41cce11c0350d18898c71c7003d7c44721ab30b0ee21801a82d444b1c7042bbb484ff5918238b3880086a1a3112871c105c178357c46ae0b0ee20011a82d444b1c704209cd787d118d81c5ac80046a0b5112c71c10931e0a9ee41d60716710010350d188a1c7001d787c1b08cac61f40700200d434614471c1013f49a3c197d187621c800030ad18891c704032bc87b7e99061d90720000d434614c71c0095c402af836b187321c008030ad188b1c700254ce2a3f4ba061cd0700200c2b44c4471c1010f9ca47ca91187348c400030ad18891c70402e2f81bf591062d90710000d434614471c100d7c046a836b187921c400)
(.leaf 149 0x1a845c4632871c70688b11df4c63607323b801)))))))))

private def row0_0 : RowInfo :=
⟨0,0,0,0,0xffff,⟨0,0x1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ffffff5e6c1fdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ffffffffffffffffffffffffffffb5af9bf2ebcdfbfff75d93b9cce9fedfbfff80008a30b42252c9320e1cc254208401e0e0413a72191102482675e82480426df0980000080000000000000000000000080000000200000000000000000000000000000000000000400000000000000000000000000000000000000000008000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row1_0 : RowInfo :=
⟨1,0xe0,2,0xff00,0xff,⟨0,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000100500ad000000000000000000000000006802808bf9800000000000000000000000000000000000000000000000000424002400420140100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x42031601200000000000000000040200000000000000000003000400002000b2190800da6ebc800764000000000000000000000000000000000000000000000000000000000000000000081000404000404004000c12241401152281048880520407e29fb810a49e4d72be3fe76000000000000000000000000000000000000000000000000020040000000004000000000000000000000000000000080000000000000000800000000002010000000000000100000100000580a028005098000000480204122a10300201853ee4aaf55108383eebda67fbce1bbff0000000000000000000000000000000000000000000000000001000000000028000000200000080000000002008008490100028664420a14670a19a1d9edf1ba400000000080040000020a3⟩⟩

private def row2_0 : RowInfo :=
⟨2,0x320,2,0,0xff,⟨0,0x4180000000000000c000000000000000000000000000000000201800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100026000010000200000410000001000000004000000008080428916880000000000000000000004800400040000010000000800000020000004804229038800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000080000200220402001204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000100410000b3020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001011000d09240000000000000000000001,0x220001000000000000002000020800004000000000000000000000000120000000020004000804120100010000000150080508000420a0cc80810000db0eb892042400000000000000000000001000200000000000000400002000a00000040010042400100050000200a000004012a40002110080e008b51e407228cc5301041c5a100f10a7e000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000008000400000000004000000000088418020c00000008010091120000020004950101005212048884401a2b061a28903fc8030e144a81d55aebd4f71d3ceb9f00000000000000000000000000080000000000000000000000090000000010000102000000010020000005004180484a010002042801ca14e01378e21fe4d0934000000000800002450099d⟩⟩

private def row3_0 : RowInfo :=
⟨4,0x420,8,0xaaaa,0x5555,⟨0,0xc00090000202001000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100812013881c00008100044307040000100000000060480000061001220000800000040000000200000000000000000800000000202000000010080208b08004200000000000000000000000100020000000000000000000200000000000000000040010004000000000000000000004000000002008040000402000100000840010060000400000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000080000000000000800000002000100000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000,0x100b01003c0bc000203886f1e550010040168000000a40c0228007792d4871d8000000000000100480500000000486000100c00800008620e11a040605040012000010000000000002004004400210000800000000080040200e48001c200520014800002011220000304000000600000000901028c30488004800060c11200801104004480100400000000800000000240000010000180000000010040000101000000000000000000020000040000000000000000000000000804080000100000084020100000009022000000040a0400100200000100000c000000c0c400008000040245004000060101404004080200040408000000000080000000000000000008000000000000000002000000000000000000010000000000000000000000000000000100000000000002000000001020000000000000000000000000⟩⟩

private def row4_0 : RowInfo :=
⟨8,0x820,8,0,0x5555,⟨0x800000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000037000280000000010004000000000000000000000000000000c040200008000000000000000000000000000000000000000000000000000000000200900001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000010000000001020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa008901003e0bc0002003284a2ac000044000080400020000000400e00380400800000008000010248000100000000000000040400202000020000000a08308004200000000000000000000000000000008000000000040000000020000000000000000010000000000120000000222400020000010008000004c02080900000041a00101426000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x821070419267bc0841409b346ed000404820298043901e00162440c9f8cc8b0f000100000020a040400204140188202d8102590402290428d211213094a3470b104c080001000010000000000408010000000410000000000000000000800100600400000000080802100800914100400000400008a640189005803020800081001020014480000000201800000000100040000a0000000040000000002000000000000000000100000000004000000000000000000008000020000000001040000000020400000000800400000204808000200080000100000001000010400010800024100020452040c004000000200004040000000000000000000000800000000000000000000000000000000000000000000008000000000000000001000004000000000000000000008000000000000020000000000000000000000000⟩⟩

private def row5_0 : RowInfo :=
⟨16,0x140,0x200,0xfcfc,0x303,⟨0,0x8000010000000000000000000026000000000000000000000000800440200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000400011070e402a0142540a00001044000001412040080108000500180c01000000000000000201000010000040000000080000000040940000101124010080640000000000000000000000000000000000000000800000000000000000000010000000000020000080000000004000000400800098000004401044a00000000000041400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000000000000010000002000000000000001000000000000000000010000402000000000000080000100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000,0x80004002200404022808504119214a000000440608040422108040c001082c482e2a008400480012810002090a520140080080300849b00100420200100080028020000006414000600000000000000020090400021060010d02281200180001001000000a2020009280001a8402030244001280002008122040c4000000b008249140000000001000000000108000000000004010800000800000000020000200000800240000001008444800000000000000000040000200100008000108222a00000200010200808020000000040a80001002000400000004000020504000008000000000200000a2800048100c290001000400800000000000000000000000000000000000000000000000000000080000000000010000000000000000000000000000000100000000008002000100000000000000000000000000000000⟩⟩

private def row6_0 : RowInfo :=
⟨20,0x560,0x208,0xfefe,0x101,⟨0,0x10000010400000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10000c000000010800050000000000000000000000000001060520410000000000000000000000000020000000000000000010000811004010800009a0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000204400000028004000030020000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000002008000280004200020400000000908018184002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004020000000000000000000000080,0xc00000000000001000000000402000000220000001000000400000000000000000080004000000222001004000000400250000802000014a8000000000000000000000000200000000000000800000100600000000400000420000000000800200090202008080401105000030200050813400e0182090408200286443004080000000000010000000000000000000000000000000000000000000000200000000000000000000000080000000000800200010000000004000001200000012044000802010000010000005000002000210a028400441840220041800000040806208100000040091800008000230000000100000000004000000400000000000000000000000000000208080000800204000028401000000000004000249008000c040000808008102000042000200000400000020000104104⟩⟩

private def row7_0 : RowInfo :=
⟨24,0x960,0x208,0xfcfc,0x101,⟨0,0x60000000000000000000000100000000000400000000000000009000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000000000,0x1000000020202011820000000000000000000010000008000000c0900000000000000000000000000000001000000001200000290110060005000692014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010080000800100000000c8000000420040434020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000100000000000000000000000000004000000000000c0211000020440001400c10050000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000100000200000000000000000400000,0x5000000000000080000000000000200000022000040800100080800000040000000000000000000000200100404100002000102480200000429020000008000400000008000000200008000000000000040000008004120000000000401001c00200290008000004400007021000285060c025008cd82080400200290622044080000001000000000000000000000000000000000000000000000201000000000400000000000000080020080000000000204080200000000802001000000004024500080800010020c20800880010a0000028092400400005012008000300c20628450900a00888002290000163880000000000000000000000000040000004000000040000004001100040000060001804050000000020060081000d001000200086005000008a080081c8040080400000000000000100108c8⟩⟩

private def row8_0 : RowInfo :=
⟨32,0x240,0x200,0x33f0,0xc003,⟨0,0x8000000000000000000000080022000004000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000402003051940491080204d01002180100880170000006040002004201240800000000002012c100420200022240080110000000245012000008c9240000002000800241400000800000000000000000000000000001000000000000040000040000100000000060800000402020400000020024001100440080044800009481000014a100000010000000000000000000000000000000000000000000000010000000000000000000000000000800000000000000000012000000040000002000000000000000020000000100000000a000080040000002400000000010000000010020402000000000200000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000,0x800004460210500000030109a4f2000000081000050e40000142f72024c1c086005070004910042080288002a4a212c0020382021680042800800908812810c0041012001046000000000100200042800264800011020801101092200a24000301040800900010001408004c02080a4840020000304012808300600010100002400100c81100210a0c80000042080000000006100000080010020000020088200000800244610000000010000e0720008040a0000012001000011250080800a03000010420100800000500020080044380003002000c00840004000000080c00020000000242a010200ce505000025000009000400000400000000000000000000000000000000000000000000000000080000000008020000400000000001000004000000000000000000100000000000001020000000000000000000000000⟩⟩

private def row9_0 : RowInfo :=
⟨36,0x660,0x208,0xb3f2,0x4001,⟨0,0x100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000,0x22000000000010110120000000000004a000000020000004481019c000800000000000000000000000000010081000000000000401024c8800440200100000000000000000000000000000000000000000000000000000000100000000000001000000080000000000200000000008000000000100440002c000020048020021001600000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000200000204000010000000000000000000000000000400000000010000000000108000080010422020008004101000053004400c40000000000000000000000000000000000000000000000000008000000000000000000000000000000001000000000000000000000000000801000800004400000000000000000000000001,0x2000000000004010050000000000000000000000000130400c08004000000000000000000000000000000400600000001800824201800030840000000000000000000000000000000000800000000c0000000000040000100010c20000400000000000420000040000800000080000200002284c00000c20214002210010082058800000000000000000002000000000008000000000000808010000008100001000010040000800000000010000044000000000080004000820014042012080000800430420064920102000040901001926018200004938a80601000200108007040201904005210400480a281000404000000000000000000000080800000840000000000088000002300010000000140002500000810462800148008401010000441040020020100a0008c300a0004000000011200406220c140⟩⟩

private def row10_0 : RowInfo :=
⟨40,0xa60,0x208,0x33f0,0x4001,⟨0,0x1000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000,0x10000002080114200000000000000020000102800020000021000000000000000000000004800000000108200000000030000212202008184048052000000000000000000000000000000000000000010000000000800000000000008000000000001000000000000004400001000204008000040620081000200080000820010000000000000000000000000000000000000000000000000000000000200004000000000000000000000000000000000200000000000001000000200000000000008080000000080000000010000000200000000000100000000000020000410040002400000048044d2081000848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000008000100004000801000000000000000000000004,0x8000000000001000000001000400000000000000000000000000130000000002000000000000000000000000200020000202920001040020201800038808101000400000000000000000000000000080000002400000080010000024000108000000004004000000100810c4010400c0700020020100020cc20040c200a401224000020001180000000000000000000000000000000000080040400000810000000000800000300000000080400002000000002000001040080000000000000010001009460008100100000012100a000045a9a14d02080a8165460400142110b0002202003045023111881430002000201410880000000000000000200200000000000020000010000400000058000000400222006100c2181014004100201a1050000006453000540010006460801c065064200000000020c000200221a801⟩⟩

private def row11_0 : RowInfo :=
⟨64,0x440,0x8000,0xfffa,5,⟨0,0x2000000000000020000021022000000000000000000000000000002800000000000000000000001000000000000000000000000000000120000000000000004040000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000400000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000,0x3404129040000210f0224e50082080000000c4002a2a1011021680401801820000844800000000210000a00000000611900400208e05b6c0820092212d0000400000004000000000000000000880002408800000200000020006000004000014004018000000000194c0024410401002000000052002004c202000040000921500000180800000000000000000020000000000000000000000008000000000000080040000000000008000000000000000000000800000000000000480000020000041000000000200000001180800002800480000000040000000000020000100010000402000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000040000000000000000008000000008000002200000000000000000000000000,0x340412b0000200002d0b332e0011000e08100481a080100005809a20c013c1800400000100080044092004011080a11841030824508001c4f620868a92a281000046400818000042380050320000010080004412388061820000080480000825800880407dd801934010002000400214806000100520a880a0201012301a00700981b804240100040040000000001080000008000202202800000000000000000000000000000000401000000020000020021200000020004008020040081800008400100000000000000404a082900030400000000000040008005000011498402080040058006020014210044e0800400008000000000020000000000000000080000000000000000000000000000000000000010000400000000000000000000000000800000000000010000000000000000000000000000000000000⟩⟩

private def row12_0 : RowInfo :=
⟨66,0x760,0x8001,0xfffa,5,⟨0,0x200000000020000020000000000000000000000000000000000400001800000000000000000000000000000000000000000001000800000008000400000040000004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000400000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4000000000204042080000000008000000a200000080c0aa0002000000000000000080000c0000248000000214c312000111010020220010800220400800000004000000000000040000000000000000000000001004000000000200040000080000000000000801400100000000000000000280400000a0142002022440200100700c000000000000000000000000100000000000000000000000000000000000400000000000000400001000002000000000000000100000000001000004000000000000000000000288000120822c0600800044000000800500000002000a0201c20100004000001180020006100880040000000000200000000000000000000000000000000200200008000000000802400808001002000000000000101001040034050000050200000a009100000000000000000000000000,0x2080000000000000000000000000000002000000000000000000000000000000001080000160000002000808580000092298802000400000000000802040000001000000000200000c0200200000400004408003084040002021d08001002000a40142502e2004000008104084030208010011218020003002660000000000020000000010508000608400002180042410024008000000000000000000000220080001032100020100890008000200020000002888c0000002000000020408120200100200424200812920051402040000001e8a8048208018800c80140086804048004516282124000001005040044002000002000500000000140800220140000000000040800009120984000000302c008c004000110e001c00030851000442108c22aa0010202340a201089cf0240088002⟩⟩

private def row13_0 : RowInfo :=
⟨72,0xc60,0x8004,0xfffa,5,⟨0,0x4000000000010000000000000000000000000000040102400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000100020101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000,0x1243800000000000000000008000008000000aa008000000000000000000000000000000000000000000110001210200020488264200000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000212000000000001440040001400001030441a05a480000000000000000000000000000000000000000000000000000000000000000000000800000000000000400000000000000000000400000000000000000001000000000200000004000000300000802000000000400000000000000008040a004001004009044004288000060210000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000000000060000000018001000089040908000000000000000000104004,0x200000000000000200000000000000000000880000000800020800000000000000000000000000000000000000008000420400002102023902a9f0205400000000000000000000000080000000000020000000000000000000000000402000800024008000440200100100022218020c000800430848938300e0085011801a41c0d00000000000000000000000000000000000000008008000800000000000000008000000400000020121000040020000810000040000000000000088400810440004001404000100003800044260181500000106129080004098211088478090040c5414112180000024a601003b030000000000000000000000000000040000080000000000001001014002000400044e001000010411b0001050c40021007131001026004808c4011041c02041840000000048000000b2008dc⟩⟩

private def row14_0 : RowInfo :=
⟨0x80,0x840,0x8000,0xfff0,5,⟨0,0x800200000000000000000102082200000000000000000000000080400a002008000000000000000000000000000000000200000000000240120000000040040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000100000010000000000001000900002000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8002940630a144000a40303600d0001010000080410024200200001d8002050480000000400100008000802200882140021c88058d004400224882025820250080000000000000000000000000000000000020000140004040000020004108000804040000004000100120000048243040010022802090124004819240800900809400401d21000000000000000000000004000000000000000080000080000000080000000000000000000000000010000000200000000000000000000000000008100800000040000000000000010800000000080000000040200400040050000000000120001000010000000000000120038500000000010000000000000000000000000000000000000000000100000000000000000000000000000000000040000000000000000000000000000000800000000000000000000000000000,0x600006400c00e212c319a00000140008a4184102840c2a0011f2765d28000000010800000001001080040014108322400102124a04007a48cc289902f1a100000000080000000000000000020001600000000010900800220000000042000000140402d80020100040010020801001fc470b009e28720420150505440447041013844200000000000000000000000000400000002000000000004002000000000000008000040000003000000004040000040002000018840000100a04000800020081809000120000008040000001042000800400000002800004000020000000242005104608005013028460001040000000000000000000000000000000110000000000000000002000000000000000000000000000020000000000000000000000000000000000010000000000020000000000000000000000000⟩⟩

private def row15_0 : RowInfo :=
⟨0x82,0xb60,0x8001,0xfff0,5,⟨0,0x200000000000000000010000000000000400000000000020100000100800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020000002000000000002040000001000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000400000000000000000000000000000000040000000800000000000000000000000000000000040000000000000000000000010000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004,0x200000180000000001000808800000008288a28004900000000000000000000800000400000000000610000100000040a2005480200910000000000000000000000000000100000000000000080010000000000200000004000000002010500000080100400060000081000000021001004028002122003441a00800000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000090000200000008000008400000000000008200000000040080228000041080240200000000000820800902000022000040000740000101080204281008023008000400000000000000000000840000000000000000000000402000000000000008800000000000460000008040800002000549000000000040810011420430200000000000000000004000,0x200000200000000000000000000000000000000000100400080001000004010080004000180200000000000010000000000000000000200000000000004000200000000200401002200002010080000104000000100000041109800001200001100849230b04085680471021000000000000000000400000000004001400018000820000000000414000004000000000000001304120001000000020000040000000220001408480160020c00046040100c001011100201410000440120028002018806411020060a309c1540012c000011954271c5a10e042315000000000400000080602200000000018086402001060000040c00100204000400050000400400154020200a040000c030812600050002108114d06d1190090680040040600009204404804⟩⟩

private def row16_0 : RowInfo :=
⟨0x84,0xc60,0x8004,0xfff0,5,⟨0,0x100000000000000100000000000000000000000000000000080080000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000b040000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000010000000000000000000000082000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x300000000000000000000004000000081a7c40000000000010000000000000020000120048000000000010800060028009208210800000000000000000000000000000000000000000000100004000004000020000400000000000010000000000000400100200060020200000082001220a100e040c7110020000000000000000000000000000800000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000400000000000080000001000004000008000000000401000000200210808000001002811000a00c000108443104022510000000000000000000000000000000000000000000000000000000000000000000008000000000000040400000100000001000008010000810001800006030000000000000000000200801,0x20001000000000000000000000004000001000040080000000000000000000000000000900001000000000002000098003401090010800000000000000000000000000000004000000000000000000000000000080000000020000020400000001000000000400001c020009ce012a104041d81120d616453240c000000000000000000000000000000000000000000800000000000000000000000200000000000000020000000500000000000000080400000000000000080000044000000000800000100400100200000038040084520040222000600108027d4240911601e18468ce08c10320214c00000000000000000000000000000000004000000000000000020000000000040000000020400000a0004000500014900000480005802708812780020000223c0000000000120024002102⟩⟩

private def row17_0 : RowInfo :=
⟨0x100,0x180,0x200,0xc0c,0xc003,⟨0,0x8000940000800000040001051800000004000000020480020000822000012080000000000000000008000010800800410e0400000020a25000400010800800000000000000000000000000000400080000000000000004000000008000140802000004400000000080100008010420240001010080200000400000020c00208502125080000000000000000000000000000000000000000000000000000000000000002000000000000000000000000800000020008000000000000000000000000000000000000000000080000000800000908004020000000000000000000000000020020000005040000900000000a000002000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000,0x10c0440242700050440020084102000026000a400067124240310480084804008044400011062000000108009a5a10000c0c0500048201a0400802c80b11808804004010001000024000004208202000010010104000010000120000010040302400000000038010800060000810404021040680004006494060b0427018000a8600140907000000000001200000000000000002000408000000400001000000004000000000000000000000200000000000000020000000000000000000000408000800000404000000003010010000002001081018000000001000000000000000010024000009100822000000000040018d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10004043012918010000204808220600e0002446116c9c894888800004000010010024000400800106000008282410843082008079406248162c09040120800020200c0a00000110003c00001001008808100000182001006248a020100008000d800a0040502112c0000a0006044048218a180406100092808140c061808d14000000000000000080000000002000000000000800000000400000000000000000008000000000000020000000004240408000018040010820112000800004000000800100000400004200000000000400000000000800e00000100000000002800800040000022204030a05000008000000000000000000000000000000002000000000000000000000000000000000000000000000000001000004000000000000000000008000000000000000000000000000000000000000⟩⟩

private def row18_0 : RowInfo :=
⟨0x104,0x5a0,0x208,0x8c0e,0x4001,⟨0,0x8000c00005400000000101840100000000000000000000200020008988824000000000000000000000000000000400000000400200001020020001000002000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000004000040010002000000000040000008800002000140003981000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000010000008000080400000000000420000002000002000020000000000000000004210000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008400000000000000000000000000,0x4000000000010318400000000008000400400400020040048020cc000000000000040000000000020200010400000000a00008c00021000a0812a881000000000000000000000000000000000000000000000000000004000400002000080000000002100000500000100800000040004000007000012018008821c0604007010500000000000000000000000000000000040000000000000000000000000000000000000000000000000000400000100000000000000000000000000000080200000000000000000001400000000080160200000408000068400010a080298098a00050500004100008042080408540000000000000000000000000000080000000000000000000001000002000000080200040000000000000400400110000000000000004804010001010000410000000000000000000210880,0x100000010000080000000000201000000000000011440000000800000000000000000000200000000000040800000104000420402043000010000100000000000000000000000001000000000000000000000000000000004000000000020000000000000061000000000001000200002000400e050a088000205010010289090000000000000000000000000000004000000000000000000048000000000000200100000000804000020000034000000000000000000080030000000008000084201008800422002800000080000000202004040c50814002000082000846784000080000211048c600a0232021480000000000000000000000800000000000000000000888200000000100108003008005000808000232200080140004000000420009a0829083828002080a04000200000816000122000044⟩⟩

private def row19_0 : RowInfo :=
⟨0x108,0x9a0,0x208,0xc0c,0x4001,⟨0,0x885400000000000040000000000000000000020200000084890824000000000000000000000400000040000000000000000000400004003080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000008000000400000102002028100021580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000010000000000080000000004000000000000008000000022000000000008000004048000040d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000008000000200000000000000000000080,0x24030000000002118c00000000000020400040400001008a088680c000000000000000000000180120200010800000400a01001021008c04a9010241100000000000000000000000000000000000000040100000000000008000000000008000000000010000040000200020000120000000084000442000010002642900484290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000400000080000000000000000000000201000004000000100000020012000000420048810206204208825a0040014000090a62040c800140090800000000000000000000000000000004000000000000000000000008000000000000100400000212000000040000000000402000000021800000022e000800040000040008000040000004,0x3000000000000800000000000020000000000402100888800808000000000000000000000000000000000008000001242020000000010a00140001200000000000000000000000000000000000080000000000000000000000000000000000000000020000e0000000000001040640000104800c13c800200125029001a40d1200000000000000000000000000000001000000000000000000400000000000000000000000a0000082000010002000081408000000008000000000020000100000100000004010000190016182204020040890200a000000210029820008003006004044100c00000002000001c00800000000000000000000410000004000000000000004612100140000800040002160000000300002041104004000400010100104100688c0e0011602c20420000000000080002409232894⟩⟩

private def row20_0 : RowInfo :=
⟨0x120,0x3c0,0x210,0x3c3c,0xc3c3,⟨0,0x440005000000000000020000000100000000440000000000000080000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000800000000000001400000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000001,0x200100000000008108000800000200042040800000000202000208c0002000000000000000208c0100000410800000400100002001064400018102c0120000000000000000000000000000001000000040100a00000000000000000000080000000004200000000000200000000010000004020000440200010800000c10080084100000000000000000000000000000000000000000000000800000100000000000000000000000000000010000000020000000000000000011000040000022000001080800000100004008000902000001010000400000010210290a000291071020011100814004a04032080000c0800000000000040000000000000800000000000000020000000000008000000000010100000000216000a000400000420100040000010008610800004200c0044000004000000003000a801,0x100000030008000000000000000000000000000000000400008000000000001000000000000000000000040000c011040024200000020148140000000210000000000000000000010000800000402000000000400000000102000008020000001000224000c0000800000000000200480088c00000ca00b00000580100800408000000000000000000080000000000001000000010800001000000010000110000900201080010408000000000204800004000000040000004000000100886020000004110001250020000418028100200090004041000802002b8200109027244000800100f304a4400aa25008000000000000100000000000000000042040080100000100840008000000000020061402102881102420221060050000010405041441000020000821402400c0000000100000800613221a880⟩⟩

private def row21_0 : RowInfo :=
⟨0x124,0x7e0,0x218,0xbebe,0x4141,⟨0,0x800000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000,0x200000800000000104000000040200002004000000200002482008c00080000000004000000000008020001000000000000000000102140800800a00100000000000008000000000000000000000000040000800008002000040000000000000000000002000000000200000000000000000000000406001800000000000000084100000000100000000010000000000000000000000008000800000000000000000000000000000000002210000000000000000800000800000100000000020000021000010000000200000000002000040000000000000000010210a0002900100000100000140000000320000004000000000000000000020000000000800000000000002000000090000004000000010000000000000c0000000000010000100000400010004010000400400400020008000480000010010800,0x100004000000000000000000000000000008000000000000000000000000040000000100000420000802004000000000000000000000811082000001080000000040200000020060000000010400000800820000100020000040000800000000000200000000c000000a0000000010010002010800000101400600000208000810000050000500000080140000080081042011080019021300800040000000000240200000440008000200800100000010080000000000089000020400000000800000024011040004100100000000200008407040000800000210400400a021000001622000400012000002000082d00002040000000200088860000200010002000200082500808800020022008000000200000042080000020000000000000800000000100108004472000000⟩⟩

private def row22_0 : RowInfo :=
⟨0x128,0xbe0,0x218,0x3c3c,0x4141,⟨0,0x4400040000000000000000400000000000000400000010008040a0000000000000000000000040400002000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000100000000000000000000000000000000000400000100000000100000800000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400000000000800000000000000000000000000000000000000000000000000000000008000000020000001000004000004008020000400000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000010000000000000000400000000000000000000000001,0x100000020008000000800000200002004000000000202000200a010202302008001000020c80042000010820000010103002001000008010500001000002080000000000042000000000010000000401008400000000000000000000800100000040100000000000008000000102000000800004400000100002408000020800000000000000000000001180000000001100800008010000000001000000000400000000000002000000104000000200000000000000000100020000000020000000809000000008000000001020000020100000000000000100a02001000070000005000000004a04020001000808000000000000400020000000000010000000000000000000000000080000004400001000000002100008000408008400000040000000008000000004000800000000040008040060000804,0x1000000000000000000020000000000000000400020000000000000020000010000000000000008000000400028001040020200000008000000000000010000000000080002000400400900001400000020080080020000100000008600000000000020000c0000000800000000200000000800010c00020000040000000010000000000000000000100400000000105100000005c000081020000080200029210802e0080800000820000000020080000000c000000002000001002100810000010000000101250080000418021000300088004020000002100a0000200003004000004000c0000000000000080000000a800000100008244c14000804040c00019080404002002140000800000006300000210100040043002004020000014100004000200404000140240040000008583008000201021a800⟩⟩

private def row23_0 : RowInfo :=
⟨0x140,0x5c0,0x8100,0xfffe,1,⟨0,0,0x220800000000000000000c000000000020800108008000000000000000000000000000000000000000000000008210648022880364800000000000000000000000000000000000000000000000000000000000000000000800000000000000804800000040000012000000000010402000001010018231441101040000082000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000040000000000000000000000000001020002000c0000003000008a2000000000000050200000008001000a0440414000094060040c800000000800000000000000000000008000000000000000000000000000000000200000000000000000000000000000000000000000006004100081047200041e040c20000000000040000000000004,0x100000000000000000000000000000104980000008000000000000000200400000000000000000000002400a0000020030800102000000000000000000000000000000000800000000000000000040000080000000000200000000182014080200000104402010000000821201002111800190085121800a50c0a00000000000000000000000080000000000001002000010000000000140000002000002000000000022000100020000810008000000080010001008008000400000010005021100002100140a2200102200030200c100042000211c68311000c40084040100904020680a20009a148008000200004000000100000000000000090000000200000009490000100400000400100001102830021040040000200105803003017c140010102128e0d124000002008000000430208c6⟩⟩

private def row24_0 : RowInfo :=
⟨0x148,0xde0,0x8104,0xfffe,1,⟨0,0,0x200000040000020080000080000000000000004000010200000080080000000040000000000000800000000008000080000000000104c00200000240800010000000000000001200000000000000000000000000100000000000000000008000800000000000040000000000000120000000000000020000010000000000400000000000800000000800000000000000000000000000000000000200000080000000000000000000000000000000000000000000000000400000000000000000040000000000280000004000000300000880000000000000040000202000100000a004001000009086204088000000000000001000000000000000000000000000000000000000000000000080000000000010000000000100000000000000000000060000000010000100008040900000000440200000000000004,0x10000000000000000000000100000000401200020000000010a00100000000008000000c80000000000000000800001080004000000040000000000080400200000020000014080a00100004000010000400000040000010800080005001000a40c0000200040a0100000000000000080840000400000e000000000000000001402002000002400000008120000140030000810088000000080000000008000204040000000004001100011004140620001000000102008000000000201000000000004004040100800000002000001800204d0023020080000040004000088000001900000000001018014000022004000406004010030002b0411050860004000101001003046c000400104000204100000080040c0000009020894⟩⟩

private def row25_0 : RowInfo :=
⟨0x180,0x9c0,0x8100,0xfffc,1,⟨0,0,0x20100100000000000000040000000080008080004080000000000000200000000000800000000004000000000002102480209041048000000000000000000000001000000000000000000000000000100000000000000000000000000000000000000000000001000000600120600401000010902080e440910901000000000000000000000000000000000000000000000000000000000000000020000000000002000020000000000000000080000004000000000000000000000200000000000200008080001000000410000000000000006100108080080200a04051080004100104290001440040000000000000000000000000000000000000000000000000000000000000000000000000000000420000400440100000000000000000800002001038a20120040000000000000020204801,0x200002000000000000000000000000000000008080100008000000000000000000000000000000000002000012020000000a0036000040400000000000000000000000000000000040000200000000000000000000000000000400000000900000000010000000000080544c00021800008104848a301a452084121080000000010000000000000000000000000000000000000000000000000000000440200000000008000020000000100000000000000004000800080000080080280000008010001020800100241000000101408340006400060220088068309026e42000840000414aa86020227206140000000000000000000000020002000004000000008008000000200020000020100000042000802003900040058000010000001401080470090810632886132200000000a00000020002806⟩⟩

private def row26_0 : RowInfo :=
⟨0x184,0xde0,0x8104,0xfffc,1,⟨0,0,0x4100020040000000000280020000000200010020802040000000000001004000000000000200000200000020000000004000000000420801000000000200000040000010000000000000000000000000008020000401002000000000000000861000020008000000010002004000004000000000028020806040010100000000800000100000000000000008004000020000000000000000000000000020000000000000000020000000220042000000210000000000000000000002400000000100000002004000000000080400004004000800004100108080080000000040100004000008042000000000000000000000000000000000000000000000000000000000000000000000000080200040000000000000400400410000000000400010800010001010000010000008000400000000210800,0x4100000000000000000000000000000000000000000000000000000000000000000000000140020000200000000004000000030000000000000400000000000000020000008041040000200000000200000000c0000000000000000000000020000081400000000080000800002006000a000800800020500040000000008010100000006000002020000000000000020000000010004800000008010006000010000080400a0400000350000000040000000004800200000000080000002010200020a0000000000000040010023004000442004002000002000806684800080000202408c6000003202140000000028000000000000080c80020001002004048888220000000030010880300800000000000003120000058010048008000100988031080020022080004004200040a04108120002000⟩⟩

private def row27_0 : RowInfo :=
⟨0x200,0x280,0x200,0,0x303,⟨0x2000000000000000000000004000000000000000000000400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc40024001340001002434280600108884001020200080004004200a400800200018a008000000000000142080202081108000c0008a0000032180000822820000000000200000000000005000000000000000000000108a00018000008000c0010008001000000020000800a000200e0000102408060002440000102820000200250440000001008000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000001000001000002000000108000020000000000000000220082000000000000000000029020a0080018230010400001000800000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420000000100000000000000000000000000000000000000000000000,0x212100c610108000846069830041200a0402010000800402641981600501c0610008000080008400201a004201c0001a08c0802000042008020b90088c00800000100000004000801000014102208404010100002241a0401024600000001802400000020400008400010000320424240004a02090064008890ac0100140828d000415ae20000040001000000000000000000240000000008000008112000001000c00001001002000000000000800800010000000404000000000000000000000080080400010025000001109000000800148101008002144108004001008020000010440008811000020008000012201c900000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000002000000000000000000000000000,0x1000204000201008020688100000001000210040c82008040941630035100000000022008000480002840000106004818000000100100522644008004490002c0000004010100000484001000000000400000220100018100001008101100000020c00020000001410c010200004300040112443a208454000060404201a0602c091800000000080400000018000000000000000000040000000000000000000040204000000080000000000000000000000000001000000000000000000000000000000008000000000000000200000040000001000000000000480000000008200201001120408001404021000200040000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000⟩⟩

private def row28_0 : RowInfo :=
⟨0x204,0x6a0,0x208,0x202,0x101,⟨0,0x800000000401000008010100001000000000002000000010000001100680400000000000000000000000380000000400001000000001000200004000080082000100000000000000000000000000000000000000000000000000000000008000014000000000040000000000004000000000200002000000000202000b0812006a1000434800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004800080000010880c0000000000000000000000000000100000102000080040010000010001000000080100440810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000010040000100000002010030001000040000000000000000000000,0x10000000810818030800200000001000002000200001824084528000000000000000000000000020010020008200001000006409040a20c0802a0008000000000000000008200000000000000000000000000000000400000001001000000a00100000000000080000000200200400680d8000000008481380a002a0482d108000000000000000000000000000000400000000004000000000000000000002400000000000000000000000100000400000180400800080000000000000000400000000004081000000020004042000120000000000000038600030a0000a0808a42068502200012c200028244009100000000000000000000001000000000020801000000000010000000000000200600080400030010000000000000004011010000410001800110040500422300000010000000020102028c1,0x200801000000000000000000020000001410100010000000000000000000000000000000000000000000000000000802020004080000000000000000000000000000000000000000000000000000000000000800000000000000000004000000200000001040010411030021000002180048084320830004280800000000000000000000000000000001000000000000000000000000000000000000040000000000000008040000000080000000000400005000000000020040000440024000201001040000500010204020020004000008024088008020000000020080120081840080080300000200000000000000000000000000000004000010000000000000010800000000000000044000200100048200008050000480000000000100850803072002049020840000000004220032102522⟩⟩

private def row29_0 : RowInfo :=
⟨0x208,0xaa0,0x208,0,0x101,⟨0x10000000400000000040000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000200000000000000000000040000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x450002104800000010000000000000000000000020000012200c84da0b41000000000000000000004000000240000000880100000000000024403000a201400800000000000000000000000000000000000000000000000010000000000000040400000020000000000000001100000000008064000440082020004410248095401015a4000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000200000200000100000000010000000020001020000000000000000142108080000110800040100010004001080100002040000000000000000000000000000000000000000000200000008000000000000008020000000000020000000000000410000100000010010000000000002620440000000000000000000001,0x1087080000000000000000000200002400c80088303000000000000000080000008000000000000004002001004011164400218a06d4018000000000000000000000000000000000000200000040800102008000200000200000000300000080000a00813000202104400c8004e4208800a0882002400e0402917a400000000000000000000000000000000000000000080000000000000000000000000820800000002000000000100000000004000080400000000080000080000000000000040021001830000002200400080000000080048000218420008021088080002400101640049e182208200000000000000000000000000100020000000000000000000000000000000008000080000400000020001460000000410005100100180000081030211050002040000100000000026404100,0x20000000000000020800000000000020000000000004008000003010000000000000000000000000000000000000000000000010208000300002c090000000000000000000000000000004000000200000000000000010000000000000000000000200000008024180000106009100000640100800808020808012400d8a0011800800000000000000000000000000000000000008000000000000000000000000000400000000000000080000000000000020000000000000002000144000b08000000004000001000042000840400010001000005100100087000008e000a0400600040004210a080020040100030000000000010000000040000000000010000000000100000000041400000040308008000000010088000010010108010000010181001000080001102101020380400200100040000020220c5⟩⟩

private def row30_0 : RowInfo :=
⟨0x210,0x3c0,0x210,0,0xc3c3,⟨0x10000000400000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000008000000000000000000000100001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x450020020000008000000881000000000000000000000010000604080c41000200000000040000010482000020010001040100001000101024001080002800000000000000000000000000000000010000000000000000000004000000000004000010000300000000000008204000000000002000000000000000008000002100043424000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000820000000820000400000000000000000000000020080000000040000000000000008000280250a02010400801004804090000072900000000000000000000000000000000000000000000000000000000000000000000021000000000000000000000000010000040100000000002000020000c20040000000000000000200000,0x800000000000000000000308190300000000000000800000002000c0062824410000000000000000000000000000002000000000028000000115006010c0806b80000000000000000000002000000000000000000000000000080000000000000000000000001000000040080000000002020400804006c000040010400183a48020060d14080000000000000000000000000000000000000000108000000000000000000100000000000000000000000000000400000040040000008008009210000008442000001000101000000c0204040022001000000020024080604002008400080a18a020e0604041200c200182800020100000000000000000000001020000000020801000020000000000000000002000004000000008000000190090140004900050001880200440110302030002200000000040008004160021c0,0x4000000000000080100000000000200000000008040900008000000000000000000000000000000000100100000000002000100080000000028020000000000000000000000000000000000000000000040011000000000000000000000000400000000000008000000103001000005240802400c010201000024a28424100000800000000000000000000000000000000000000000000000000002000000000040440000000000404000008000048000020000000000000000000040200000004400200088004000042200080004000001020090000010421000008000000000228080020080c0c000080480042810000000000000000000000000000000000400002000000404000010000004008000048081201090008000000080800410001008000500048a01500850848000840000080004000000101d8d⟩⟩

private def row31_0 : RowInfo :=
⟨0x214,0x7e0,0x218,0x8282,0x4141,⟨0,0x800100000100801000100000010000000000080000220000000000000804000000400040002000000001800000000000010805000010000000040000800008000000000000000000000000000000000100000011000000000000040000000000000000100000000000000000000000000200008020000000000000000001000000000004000000000000000000000000000000000000080000000000000000000000000004000000000000000400000000000000100000000000000000108000000000400000000000000000080c0000000000200000000000000400000000000020080200001040000021000000000100000900000000000000002000000000000010000000000000000000000000000000000000001000000000100000000000000000000000100000000000000010040000000000000000000000000000,0x30810010000000000000000000000000044140004400000000000000008000000020020000000100000000010000001000020c0800a02000000400000000000002000000020000000000000000000000400000200000000000802001000000000000801008002003601800005800000000000018024000020080000000000000000000000000000000005000000020040000000000000000000000020800000000000004000020000004000000804000000000040c0200000010400001000000000000000220010040000100000000002000000000000800408080820a0604000002088000001000000100000200021000000040281200040400000801080100000000000000000006200004080004000000002100000000004000010000200000000000000000000200000c0800000000001002080,0x20000000000010000000000020000040000000010000000001000000300000000000040000000000000000000000000000008020000040800000000000220020000000010000000000000002008000000100400000200000110400004000000000004000808000000180100000000080000000100000000200280040000000000a0000100080400a00010000000000000000001000000000020000000000000040100000000004048002008008080820000000020000000000000000000044400020008000000040200100000200000020284000000022000008000000000020080000000800000000000000000080000000040110100010001200000000000040000000001000000000800008000040000230014040000000000000490000000000000040000040000042000010000000000020000100100⟩⟩

private def row32_0 : RowInfo :=
⟨0x218,0xbe0,0x218,0,0x4141,⟨0x880800000000000000000000100000100000000000000000000002010000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000000000000,0x4408040200000080000000000000000000000100204000100008050008410000000400000400000800820000400000010c0100000000000024400000064100080000000000000040000000000000000000000000000000001000000000000004040010006200000000000048000000020000804020000000000000000000040100001424000400000000000000000000000002000000000000000000000000004000000000000000000000000000020000000000000000000000000000000000000800000000000100000000000800040020081000000000200000000000008080000010800040000000004000090000022000000400000000000000000000808080000000000000000000008000000000000000020000000000120002000000000410100000000000004000000010008020040000000000000000200000,0x203000108100000000000c0020080000000a0404010000001000000000000000000000000000000000008000002801000011100400000006902080000000c0000810000000010400000000000200000000000000008002000000000000000208000004000000800000202000000c006400200000000000024002004011400000011000000000000002000100000000000000200800000200000000400010420000000020000c2000000100004000000000000080000080010000400080000000000010001000004020404006201000000000000600240100200000008021080000000400100840001488000001040000040000000000000000080000010200000000020000000000100000000000000040000081000000100001000049000000010002004000101020000000000400020080183c006400100,0x200000000000040000000000000000000000000000000000000000004100000000002000100080000000028000001000000000004000000080000100000000000000040401000010000080020000001000400200000000000000000003021008085840002400808020004002400802000000088000000002000106001880000000000000000800000000000001600400020004040000001000010000008801000000002040000000000008000014020010820000000808000000004200000000402000000000000000000500000800000000020004000000080800008000000201000080000000004000008020004020182000000004000000c0000100400000230000080800000000080000050808021040000880205000008000000100000000408100800040000800410c0⟩⟩

private def row33_0 : RowInfo :=
⟨0x240,0x6c0,0x8100,0xfff2,1,⟨0,0x4000000000002100000000000000000000000000000000800001000000000000000000000000000000000000000000000000020220000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000800000020044000000000000800020000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000420000000000000000000000000,0x580200000000080000000000000004800200a2518000000000000000000000002000000000028210000010042004642094588200804001008000000000000000000000000000000000000000000000000000000100000000000000000000000400000000000010040000100a000b0000200000808000002905042002000000000000000000000040000000000000000000000020000000020403101000000000000000000000000002000004000010000008000208000804041000001001000002000480000000620002008400040400005060008000000006084400405000410060040880002472000000000000000000800400000000080000000000000000040200000000000080000000000010000200100000000000060000401011200100510102b1043c20080000010204000010424800,0x2000000000000006000000000000000000000020000008002200001000000000000000000800000000000080008000000001000000024030000040000000000000000000000000000000040000000000000000000000000000000000280000000002002000040201102001020000011000421008046000021040100805088311000400000000000000000000000a00000000000008000000000000002000000000000000000000080000080000010200000200000400000000000000000020000000000004000205000000200441060224000002024000000400008048000080001401040400251600402105902003070000000000000001000082000004000000020000000000001a08000000080000004400800010100808000400040021001000800800100800811550611040018100100010000000002020094⟩⟩

private def row34_0 : RowInfo :=
⟨0x248,0xee0,0x8104,0xfff2,1,⟨0,0x4000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020040000000000000800000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000,0x2830002000000000000000000400c000002000820000000000000040010008000800000000000283100000100420006400821882400000110080000000000001000000000000000000001000000000200000000000000200000000000000000000000010000000100400000002000c00000000000000000028050400000000000000000008002000400008000202000000000008200040880000010010000810000001000000400000000000000000000000080000080000000011000000010000020004000000004000000024000000480048000200020008040100080000400104600008c00020020122000000000000000000000008012a800000000000000002000002000010008000002400000000120000040000000000000100000000010001000011040002000200000210108006504000,0x20000000000000020000000000000000000000000000000000000000000000000000000000000000000000600000000000000000300000300000400000000000000000200000000000000400000040a00000000000000400000000002800000200020800000c0200000001020200000000000000004000000040004005080201000804000000080000000000000200001000000008102000020010002000000800080000000000100000080210000010000200000400000000002000044000108000060404000201000400000040400024000000005100000040000000000480000400040000210000002084010003000000100000200800004082000000200000400000410000011040154001080010004c00001001008808000000000821005001000001000008800110010000018400120090000000002020084⟩⟩

private def row35_0 : RowInfo :=
⟨0x280,0xac0,0x8100,0xfff0,1,⟨0,0x500000000000000100000000000000000000000000000008010000000000000000000000000000000000080000000000000002020000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000202080000000b040000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000010000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000,0x408110300000000000001800000000040840200a7000000000000000000000000002000000020008000000001002806000020c0822c005800000000000000000000000000000000000000000001100004000000000000000400080000000000400000000000000004000000000a0001810a2882018080a44001010020000000000200000000000000008000100000000000000000000000000000000000080000000004000000102000000800180000000000000020100008040000000020000080000000880001000220001080005408080010010010a000000b50600000022141034004408220443500000000000000000000000000000000000000000040200101000000002000000020408000001000008000441008400480001044400010000090014023001030040000000000082038022903,0x4200110000000000000000000000000000000000000000000000000000000040080042b0000000000000000000000000000000000000000000400000000004000080000008000202400080400000000000000800008001000200840040a1000294801018338803108204000000000000000000000000000000000000000000000000000000000000000000400400020000000000000000000000000000004010050000004000000000024480800880000010420004001040040030200100001082000000000100202004203004280818040a210d702203840000000001000000001000000000000080000002000400000000000000000000000488002000100008208408050000400005210000400040215238c12800030140000000400220024400122⟩⟩

private def row36_0 : RowInfo :=
⟨0x284,0xee0,0x8104,0xfff0,1,⟨0,0,0x8000c000301000000080011000400000000000020844080000000000000000000000020000000200080000010000000040208208080200008000000000000000008000000000400000000000000001000040000000000000000000800000010800000000000000000040000200000000001080012008000204825000000000000000000000000000000008001100000000000000040000000000000100080000000400000000000102000000800180000000000000000010000000000080000000080000000000000000000000000000408000020000010a04000080000800000200003040000010000000000c000100000040000000000000000400000100000100001008000002000200020208040000041000040001000000000001000008000180010000010000030000000000000002010202801,0x200400000000000000000010000100000000000000000000000000000000000000080000000010000000000010000402000000001000000400008008000000000400000040000000008002000000004110000081000021000400809008200002000000000000000000000000000020000010000000000000000000004000000080800000200000040000002000400040000008000000004000050000000000000000004400a0081000000000100500010000000020000000008000004004020000000020100100081804080000700000200000000000000200001000001000004001000100008000000010800000000000000084000200100008200008050000490000000000100050001032002008022840000400000224020002122⟩⟩

private def row37_0 : RowInfo :=
⟨0x400,0x480,0x8000,0xff0a,5,⟨0,0x2003001106000480040024b4404020020008000140008a000028004210042c0000000400008000084000008088001410000000004808204824100020a0c100403240000000000000000000000004800000020000041080000080004000200001000040000001002002040000902000000001180000104444000000200000080021242800000800000000000000000000000000000000000020040000000200000400000000000000000000000000000000000004000000000000000000000100000000000000010800000010001020000008082000000000000004000002000802000280010210060000000000800808000002000000000000000000000000000000000000000000000200000000000000400000000000000000000000008000000000000000008000000000000000000000000000000000000000000000000,0x3040086800404008000004085fc400000001010042048a00400630c00285001000000020250020004100009000033740500000001040405000888024126bc8000014404008000000004000000020040001020200020b00302000300c08000800580200004600000018200404040143040030422002408004040099281400100ca9001008900400000102000000040000000080000000080000020001000000000004008000000000100000000800008208000210000000000400020200080000480000800200444000000000021010001008000410040000031001100000200080400010000401081100000000000000522808400080000000410000001000000000000000000000008000000000110000000000000000000000000000000010040020000000000000000000000000000800200000000000000000000000000,0x2000000000400000030000005a8000000000080000000004800b0004120200200040000000400000000800401013008810022000008202001100a0802008047020c00000000000000000000001000000000c0000092000000000000100002084100002041080008400004440000020a0100044002840050032562050090049280000000184000000000000000000000000002000000000000000000000000100000000000000020008040000000000000010080000200000001118804000001200008000000000100100000000800020000000080000000000000280048400000000000004280080002000448102d450804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000⟩⟩

private def row38_0 : RowInfo :=
⟨0x402,0x7a0,0x8001,0xff0a,5,⟨0,0x80020004040000000000040400000000000040004100000010010000000100000000200000080000000200800000000000100400000040000040000210040020000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000001000010000001080000080000000000000a000001800000000000000000000100000000000000000000000000000002000100000040000010000000000020000000000000000000000000000000080001020100000000000000000000001000000000000001400000000000000040000000000001010002020000000000000210080008900000000000000000000000100000000000000000000000000001000000000000000000000400000000000000000000400000000000000000000000000000420000000000000000002004004,0x20200004180000004001800008000000a09080208400180000000000000800000000000800000000400212010800a400000000400000490208000000002000040000040400000000000400001000010100000010021000000000004000300040008044010040000100002000000000104010c0010001202090012008000040000000000048000000020010000000000040000000000000060000000088400c0000000000008200000008000080102000010000000000401080000000400200008000040400460090040082220601000000000800800100000000000040008500004181c80004800220002020000800000002200000000000000000800000000040040004040000041900000000840300210002018420404040800000100009100090800a41810004149408a00000040080008006420c0c,0x80000000000000000000000002000002000000000000000000000000000000000000000000000000200000000000008000012040000000000000000000000000000000000000000800001000000000400000000000000020000000042a0000000008020a000088400004000001000012009000800180010610000000000000000000000000000000000000000000000000000200020000000000000000000001004040000000010000000000820082000000000841481204200000400000000081020000000000200800001200018814410000000100141c000800000020040040c41105012a980000000000000000000000000000000800000002000000000000940010000000000800010100200408000402000040002101001802008404a400102c4408489a80000000000000a00400a04⟩⟩

private def row39_0 : RowInfo :=
⟨0x408,0xca0,0x8004,0xff0a,5,⟨0,0x100000200000000000004400000000000000000000000000040184000201000000000000000000000000000000000000000000010000000000000008400800200000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000100000000800200000000009148821104000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000001000000040004000000000000400000010200000000000000000010000022508000000000000000000020000000000000000000000000000000000000000000008000000000000000000000000000000000000000010000000004000000400000000000000000000000000,0x2000004f8000000000000000000000000408000280609000000000002000020000000000000000000000010000081000020020080f8d721200000000000000000000000000000000000000000200000800000000000000000000000000000000040048040000000030400404488e05040104008500832629049a09140000000000000000000000000000000000000000000000000000020000000000000000000000000004000008000000000200000000000000040000080000000000000002000000400010200100040110001000100000001001400004000080242000021220101c005042201a1000048000000000000000000000000000000000000000000000002000010000000000000000100200910040128400010000400004a00000580000004260202200000240000000000020122000104,0x400000000000000800000000000000000000000000000002000000000000000000000000000000400000c000020000000200000000200020028130400000000000000000000000000000000000000000000000000000000000000008000804400000000000004000000021000000000240014032012e008a4058200000220000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000012000000000000000020000000000000000000000000000000200201000040008000010000000008300088003202082060ca020080209804200440141228800000000000000000000000000000000000000000000000000010000000000000008040000004004000001800110400004630084005000048e000020a800600040000000002000000010845⟩⟩

private def row40_0 : RowInfo :=
⟨0x410,0x5c0,0x8100,0xff0e,1,⟨0,0x600000000000000010000000000000080000000000010840100002000000000000000000000000000000000000000001000010000020000000000000000300000000000000000000000000000000000000100000000000000000000000000000000000000000000000004000000000002000000000000000000800180003120020004000000000000000000000004000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000000000000000050000000000000080000400000040000000000000000000000000800000100000000000008080002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000102008000000521000000000000000000400000,0x20001000000000000000000000000000040c01028244800000000000000000000000000000001c0080000500100020114404000a08053201000000000000000100020000000000000000000800000018000200000000004000200000020000400c0400044100000000400004000c810000000080001808800202010004000000000000000000000000000000000000000000000100001028006000000000080000000000000000000010000001000800000000800010040000008000004002008000080410502000000602040010201200010000002000000280003034200011440004004004009940024000420080000000000000001000000002400021000000020008002000000000000008000000048200002034000140000001450080000a0044001031202800200200000000900020540012146,0x40000001000000000000000000000000001000000000002000020000000000800200000000000000000000000080000000000000000000000000000041200002000000008000000000000080000800000230000000822000100040008009400800800202200000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000202400200280000000041400410000000000020000804410002000004000000420400201008a04400801001080082420000000080000000000000000000000000000001080000000000000400005040000000200080000028040480080002000400018400520000f2020010c804209240000000002400000400145⟩⟩

private def row41_0 : RowInfo :=
⟨0x418,0xde0,0x8104,0xff0e,1,⟨0,0x400000000000000000000000000000080000000000000000100000000000000000000000000000000040000000000000000000000000400000000000000000000000000000000000000000000000000000000000100000000004000000000000000000000000000000000000000000000000000000040000000000000001100000004000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000008000000000000000000000000000,0x20000000000000000000000000000800040c01020240800000000100000010000000004000000c008000010000001000400000080004120000000000010000010000000000000220080000000200000800421002000000000000002002000040040000040100000000400004002c010000000080000000000002010000500040000000000000000000000000000020000000000102400008014000000000080400022800000000000040000000000000000000000000150800808000000000008000080400102000000600040000001000000000000800040000002000000002404004004184108800000004000000200800000000000000000000c10000200000800000002100000000000000000002048200001004000100000000000000080a1040000040202000000200000400900824100000100,0x1000000000000000000040000001000000000000000000000000000000200000000000000000001000080000000000000040000000000000041200000000000008020000000000080000004000030000000808000000000008008000000000002200000000000000000000004000000000000000000000000000000040000000000000000000000200020000000280010000000020000020001000000200000201108202410000080000000001400080000000000020000400400000000000000100c204000000000000080000000000020001000000000001000000002000002010140002000000000000400004000040408008042000004000000400800800000004200084005000008a0000008804208040000000000000400000840⟩⟩

private def row42_0 : RowInfo :=
⟨0x420,0x6c0,0x8100,0xff0a,1,⟨0,0x100000000000000000000520000000000000000000000100800000000000000000000000000000000002000000000002001004014000000400000008440800300000000000000000000000000000000020000000000100000002000000000000000000000000000000000000000000000000000000000040002200800180800008820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082201000000000000080000000000000000000600000000001000000010080000420000000000000000000000000000000000000000000000000000000000000000000000000400000000000000040000000001000100000000040005000000200000000000000000000004044,0x904f0000000000080000000000000400004022000000000000220000020000000000020140000202044400002001020020820504c0130000000000000040000000000000000004000000000000000040008000000048000000000000080028c00010200c000000088422400601044040008100222c000088018404000000000000000000000000000000000000080000000000000220000008000c000100040000000000000801004000020000000000000000000040000800000040000a08820800000228051800000040040000001000080100001002a090042407221121000001104030aa500044800000200004000000000200000080000000000000000041200180400110000000000010000011205d00ac01400000404010a00002c00008c40a050081000092400000000002200a3000124,0xa0000000000000000000000000000000000000000000000000000000000000000400000002000000000020001800000020004000000000000000000000000000000000400000000000000000000000000000200400061004080000000004400000008000c000000000000403000000808401a2180000001000000000000000000000000000000000000000000000000000000000000000000000000204000000000500000100200000004000081000000000000001000c0200000000000000000000000045001040208002c420800008080000280022010122300203108040100861000884100c8000000000000000000000000000000000000000000000000000010000000000000000000010048040020418001200000000600140002010052002000e404601040000000002000000014040⟩⟩

private def row43_0 : RowInfo :=
⟨0x428,0xee0,0x8104,0xff0a,1,⟨0,0x100000000000000000000400000000000000000000000100000000000000000000000000000000000002000000000000000004014000000400000008400000200000000000000000000000000000000020000000000100000002000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000080000000000000000800200000000000000000400000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000400000000000000000000004000,0x100000200080420000000000000000040000200100008002000000000002020001020000000000004000000212010400000000020020000504801308000000009000400000000000000000840000200010100000400000000000080000040000000900000000000008040400188024400000000040008100432400000000040000080000000000008000200800000080000018000000040000000000000000040000000400000000000140001040000200000000000000040080000008000000208800000208000802200000000000000400010000000001000010002000052004021000000000005470881000048000000001004110800102004010000000820040000000400000800000000000000004800000110005028000000000400000210000400000000a00000300008011000000008200022000104,0x100000000000000000000000000000000000000400000002000004000000000800000000000000000000200000000080000000040800400000000000000000000000020000200000049004800000000000000004008000000000000000040200000000840122000000000000020000000000000000040000000160008010004000000000000000002080000010000204000000000100000010200000104000040000000000200000000802000000000000400000000002410010400080028420400000000000a000220200204002031088001000200000041000000002000000010040000010000000000040000000000010001000000000000000000042900004004100001a0010040000043000400000000460000002000000000080002002002000812001⟩⟩

private def row44_0 : RowInfo :=
⟨0x480,0xcc0,0x9000,0xff5a,0xa5,⟨0,0,0x40000000000019000000000000008000000040000003404041000000000000000000000000050000001000000001000000000102002408010040088000000000000000000000000000000000000000008001000000000000000000000000000200800000804000000000000108002001000100010d0000002320080000018000000000000000000000000000000000000000000000000000000000000100000000000000000000002000000000000000040800000002000000000000004000002000080000004000200801100000046000000000010008013000000020801102210a000000188000002122400840800080000100000000200000000000000000000004004810000010004000000000204001001080a078220000044800400001001000000800a42810200001000000400000084000000008820,0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000001400000000000000000000000080000000000000000000000000000000000000200000040006128001004000040000108001000000460400400024104008200520080000001861000000000000000000000000000000000000000000000000000000000000004002000000000000000000000100008000000000080000200001000084000000420000004000400008040020050002800002080000001080003000080022016080008200000000d40100001024020800000000001000020000000000008000000000002000000080000800000040102010000010244200000200002001002402081209804088000a000102c0000000000000000000001a00004804⟩⟩

private def row45_0 : RowInfo :=
⟨0x482,0xfe0,0x9001,0xff5a,0xa5,⟨0,0,0x200000100000000001800000000000800000200000100000000000000000000000000000000000400002010000000000000040000008000000000000200004000000000000100800040000000010010000000002000000000000000020084000010481200000200000000000000000001040000000200000000008000000200000000000000000400008008000000000000000000000020000506000000c0000004008000200000000000010000001000000000000400000000000400200008400040400220000040000000201000000001800800900000000000000000400000001080000000220000000000000000000000002800000840000008000000000048000080000041002000002040000010002010000002000800000001001000000800840810000000000000000000080000000000800,0x10000020000000000400000000000000000000000000000400000000000400000000000002021480000040200000000080000000000400000000001000002000000800000010210000020000000000000004004000002200200000000000000000002000000040000000000000001800030000000080200000000800003002000000845400004000000400000000000000000400000200000000000018010011000000000061000000000000004000000010a0020000000040800800020000002800028400100200802020008080800808a010401000000008010000000002000020000060020810018020000008000102400000c0080000000000001a00000804⟩⟩

private def row46_0 : RowInfo :=
⟨0x800,0x880,0x8000,0xff00,5,⟨0,0x20060000820003000a00440a161700100040440008800082008012e2000062180a610004220080000000000100002144001224000500c448318100000817310402218100c000080000040100000000400600000000408012100085000800008200800000000220008400e10a0006015000013100802004001008004808050000100000000041404000000002004000002022800081014000000000000000000000000000001060840000000000000008020015204080000880020000880000100100000200000000a02000008201028000018022204000000000000000000000900000280e08228220000041000510802800001000000000020000000000000000000040000000000000000000000000000000000000000000000808000000000000400400000000100020000020000002000000000000000000000000000000,0x1003a3048224008c810ac1a0101000210c20401040238051910017005040014040201500000001040248000608e101610800126080020809a011100a010884022000000801a09090200a0140c0080000006000200400022404002000020009a052480560104284302c10040284034a104308026a012000860a840081d00951c115288b1e8000201800000000001001840000004000000000202000000001001200000001000200501000000850820000220800080400000000300400600804c1210080044200c4000006000100000c02004400100011a01301000040230080600110024000000000800200002000042034480000000200200000000004000000000000000000000000000100100000000000000000001000000000000000040000000000000000000000000000000002200000000000000000000000000,0x320c00000002800820a00000000002000040000000000c04060a41000000000000000008060000000000020a0080000000820a000028420114082028400000100000000000000000000000200020000001000011000000008008001000000000000508182030418022200080400800002084000860040014080820aa400288050c0200000000000010000000000000000000080000800000002000000000000000000000080000808000000000200000000000000000000040000180a00000000000000000000000000000000000000000400000000000000004000121800000004000000a0a001005001000001440004000000000000000000000000000000000000000000000000000000000000000000010000000000000001000004000000000800000000108000000000000000000000000000000000000000⟩⟩

private def row47_0 : RowInfo :=
⟨0x802,0xba0,0x8001,0xff00,5,⟨0,0x200031000000000020005000000000000052000000000400000408b048000000010004040000800000000000000000000100020420081000800014000808040000200000000000000000000000000000002200040000000000080000000800000022020008102400000000000000100228000100203006420000280004420000488c10000001000000000080000000000000000000000000000000001000000000000100000000000000000020080001000000000004008000000008010001000000000000081120000000c0084000800000400800000400500040000880408080008002880684c000020206200020080880000200001c00000000020000100200c0000040008000400000202080000000000008440000100000030000000100010000340000100000024051000201020000000000800022122008804,0x20000000020000000000000008040820204800811a081800a010698000000000000000010888000000100002010000001450020090000000480a24113080000000000000000000000100100004010000000000010000000000a000020000080010000084200400800000000000104204020011290400480090800022020004008006080000000000020000000000000001400000088000000000008000000000000002000020000401002000101022020408a008001008800800100200600049200900000000004200844800001200064000000008480000002040000802200082200c20004c044000201ac0008021000000000000002000000000080000000014400010800000828040000010081420340800182a801820220045000d22112900000c940018406340221041800c12e000800020000000000021806,0x2000000000000000000000002000000001000000020000000020000000000000008812000000000000000000000000008000000000000000000001002000000000000000000200000008000000000000002005000000080020000000406008810000061402004200c0200000000004000000000000000000000880000000020000000000000000000000000000082000000400000800000000010000001000801000008a000000000000020000000020000100200001000000001004000000000100388800820a003000420120891b100411084541148280000000000000000000000008000000000201000000000000010000000020000000100400a00402020280c0011200000001000440028802070020802608818a000000000000400000020602⟩⟩

private def row48_0 : RowInfo :=
⟨0x804,0xca0,0x8004,0xff00,5,⟨0,0x100000000000001b000000000000000004000040008000400a158000000000000000000000000000010000400100520000022000040040811301003000000000000000000000000000000000000000000000000000000000000000000000400020800000404000400000000014220024000210000800080100020400010014812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000000008001000010002500000000202204110000300001001000001900080000220050000300008020000a230000c00800000000000000000000000000000000000000000000010000001000000000002000001000000000000100004000008400000000000104c642218028001c0a2000000000000000e0118006,0x1e020000000000000006100000200000006023940000000000000000000000000000000180000000002020020900170900c002238100000000000000000000000000000000000000000000000000004000000000000004004200110002080000000000080200022100802240160040c06802840514400308080120000000000000000000000000000000000000000000000000000000000000200000040000000010800000000000000010040008410080000020200e0000020000004001000000041000000400500000010010000120005060028000a2210410220842c0821c902060405002132410000000000000000000000000000400000010200400000001000400000001030004808002101200480000500000000001401009c43022804c11400000044420000000000040000000010090,0x20000000000000000000000000000000000000000000000000000000000000000000020000000000000080000000001004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000420080000000000008802000000000019804104020a14040080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000800200400000020000000040100001000000200800100c40422004000100001402000002001010000618600200240400000000000000000000000000000000004000000000000000000000000000000000010020040006080004000000840008000a2000a002880110800c10880b300000008020000000000000⟩⟩

private def row49_0 : RowInfo :=
⟨0x810,0x9c0,0x8100,0xff04,1,⟨0,0x10200020800000000080007000000000080000000000000408200000c810000000000000000000000020040200000000022100130020002040000800220801000000000000000000000000000000000000000000000000000000000000000000000000000000000004002040040000201000024000010400000008110000400000014000000000000000000080000000000000000000080000000810000000000000000000000000000000000000000000200000000000000040000400004200000000004001001100010008900014100210010104000000401009000000000002803222213a000000502200028030000100000000000000000000200000008000000000000004800040000110000200200000000044000090000000000004082000010084000810080002020002b00cd08200000000008000022200820,0x80000000100180600000000000040820400002000c046250c800000000000000000000000000000200880000000002100020002110811d08010a0000000000000000000000000000000000000080080000000000000100000000000000001811000000000480000400a234002410014000012230000480241000000000800002000000800000000000000000000000000004440000004000000008000200000000004018000000002030000008400001040080800080020000000088800425000200041000000044002800000000000000080000010084040020180000d041822a950004240b00660804000183400000000000000000000008000000000004400400004000000801008200000280001c000100040004000054480120000904050008040e010c83110000118000420000000000200040001208e,0x80004000000000000000000000000000000000000000000000000000022000000a000010008000800000000000000000000000080000000000000000000000000000180000040000000000001000000000003800060000002000000220000000020480010400000406001000080000000000000000000000000000000000000000000400000000000000000000000000000000001000000000000880000000000000002002002002000000001000002000000011000000004040000000000000080000081240104080000020002002010080000001050810001026a0000004000000000000000000000000000000000000000000000000000000000000000000000000000800000000000500080000400020008c0110800406a909300000000000000000004088⟩⟩

private def row50_0 : RowInfo :=
⟨0x814,0xde0,0x8104,0xff04,1,⟨0,0x10000000800000010000005000210000000000000000000008000100800000000000000020020000000000000000000000000001000000004000080000000100000000000000000000040000000080000000000200000001400000000000000000000002100000000480040020000060104000400100000000000000000000000000400000000000000000000000000000000000000000000000080000000000000000100000000000000040000000000000010000000000000000040000000000000000000000000001000000001000001000010040000000100100000000000000002001100000004022000000300000000000000000000000002840000000000000000000008000010001010000000000020001000000108500010000040000000010000000000800000000000000000200400000000000048100020,0x88004000000012040000400000001004040200200000000000000000000000000000000400000100000000000000000030020400010810c0000080000200010000000002000000200000400000000080000000000c00000000000000000002001100000004400000000a0300020104080000122040004802400000000008000002000000000040001000000022002000000000000000000000108000000000200000040180010900020200008000000000000808020000200042080000000040000000000002000000000000000002000100000001000040000201000120040622004000024090204000400010200000000000000000000400c00000c0000040804000140040008010c8000000200001400010400000400004000000004000401000804000000000000800004000000060026002000200010080,0x2000000000000000000000000000000000000000000000000000000000002000000080000000000000000000000000000000040000800000000000000000000000000000000000400000000000210000000002020080000000000000000000000000000800104000000040000000000000000000000020000000000000000000000000000080000000000000000000000000000000010400000000000800000010000002000020000000000000000000022000100510000000040000000002000008000001c420004400000002000022000000000000100000000002000050000000000180150000001020000000000000001000001000000000000000000000000000010000000000000002400000000040000008008100000040000200000000022000000104000⟩⟩

private def row51_0 : RowInfo :=
⟨0x820,0xac0,0x8100,0xff00,1,⟨0,0x200005000000000000418000000000000408000000180400000400400000000000000000000000002040000000000000000011042100248204000514408200000000010000000000000000000000000000000a001000000000000000000000000000004008000000000400000000000200020000010400008200092000821291014806000000000000000000000000000000000000000000000000000000000000000000001000000000040080080000002000000000108000008408004000000000000001001000000012000140020412110010000310401000402401804000009002240210608040041000c0a0340500000000010000000000002000080002000000000000a0000040001100800004280808080000908000400604000508200001040404010210c084000100920580220020000000403a10b100800,0x200000000000800241000000000000002210000008001104000a09c04000000000000001000000004000000000060000000208000828c08000000700000000000000000000000000000000020000000000000000000080010000000100000804010080080400480001200422080002106222000844336c020089401b440221a00e06000000001000000000000000000000000000088000000000000000000000000040000000000601802080004000012421280000000000401032000402001000080000000200000000400000c104000002100010001100838222280802149000002400026d0180002660c18520000a000000080800004000008220000000100011010008000800104c0008008400122040080120410000200015480000028490a000044208006d961100c0804242b300000001000000000140a10,0x810000000000000000000000000000000000000000000000000800000000000000000000000800000000000000000400000000000000001010000000040000000000000100000000000000000000040000000000000000000000400000000000000000400000008000000041000000a01000000800030808000020018010282508020000000000001000000000000000000000000000000000000000000200000000000020020000000000000020004000000040000000040000004040003000000000010020000080014000000030001004010242044120a014008820400090100201000006810004044003009000084000000000000000000000000000000000000000100008000000024000000000201002400400000060880040256000004004402400220120200000000104c010000000000000000020040d0⟩⟩

private def row52_0 : RowInfo :=
⟨0x824,0xee0,0x8104,0xff00,1,⟨0,0x2000000000000000001800000002000009000000000000200040008400000000800000810000000000000000000000005200010000000ca0400041000800000000000000000000000000000000010010000020000000100000000000000000000000000000000000004002000002000000000000100000000000100000000110148020000000200000000000000000000080000000000000000000000000100000000000004800000000000000000000000000020000000000080020000000000001000000010000000020001000000101041100003000010010000018000000000200500006000000010008020240400000000000000000000000010004010000000000004000010000001008100000000000101001000012000000000000000010004000100004c24000000000080a200400000004000008100000,0x200000000000800001000000200000400000000004000204040009404000000000800001000000000000000800060000202008008000c28000000200000000004000000000000000000000820008000000400080000000100000018000100004000080002400000103200020080000000002240140000c03000040014002300008020100004048000000040000102000000000000080000002000000000000000400040008000004010002000040000c000168000090100870000600a0800810000000000000000000200002004004000002100010001008810200288000101000202000000905c000020001002000000000110040020020000082200000401000010200080000001409400801041032055008002001200d00001000000002000100000400080004c51000800044400002100091040000800080010,0x100000000000000000000000010000000000000000000004000000200000000000000040000002000000010040000000000000000008000020000000080001080000000001000008040800000400000080001000000010000000000000004002000000080000020000008000000000001000000000000004001000004020000204002001404100200000080000042000c0a4014000002100001002000240000124a014000000000000000000000000050000004002000000004000000000000000400210000000000000000000100018000000020000000000200002000400800460800040200080000200002010020020000000000100801000000000000000480004000⟩⟩

private def row53_0 : RowInfo :=
⟨0x840,0xcc0,0x9000,0xff00,0xa5,⟨0,0x1000010000002000000000a000000000000000000000000400000000004000000000000000000000000000000000000002200001000000000000090800180080000000000000100000000000000800000010000000202000400000000000000000000000000000000000000000000010400000400000100000800020000400000040481400000000000000000000000000800000000000000000000000000000000200020040000000000000000000000000000000000000800000800000000000000000404908010000001280000000020000400000001040000180220090000000008000081404a00004001460a02009008000800000010000000000000000000008000040000000002000000000000000000000440200110001020000000000000000000000180008004050000200000004000000904200042000804,0x10000000200000b00a0000000040000000000800200050081180000000000000000000000000000000000000000000000e102020001220108080423000000000000000000000000000000000000000008000000020000000000000000000800000000040000010000201000a000001008c200090031000010800038004000140e04000000000000000000004000000000000000000000000000000000000000000100002000000000000002000000000000000000000080082001000400804000000000000000000000400004500004000800080040080001a060080000218000800ca024040000006010c5000001000000000000000000000000000000000000000011000000020040000010000008040000200840010002001180040000010020049040124008020010614002208000000000000000040800846,0x80000000000002000000010000000000000000000000000000000004000000000000000080000000000000000000110c080028000000000000000000000000000000000000000000000000000000000000000000000000000000000040010008000410000000000000000808209000106000e880000020028000000000000000000000000000000000000000000000000000000040000000000000000000000000080080000000400000000820000a00000000300000000000000010000800000000008000020000080004004000000100220088002080100004001200851000400085000008000000000000000000000080000000000000000000000000000000000000008000000000100000002000000c0010000000403400008000400c100000006080088000000000000000002000242⟩⟩

private def row54_0 : RowInfo :=
⟨0x842,0xfe0,0x9001,0xff00,0xa5,⟨0,0x100400000000000000000000000000000000000000000040000040000000000000000000000000000010800000000000000000000000000000000000008000000008000000000000000100200000040000020000000200000000000000001000000000000000000000000000000000000000001000010000000000000040000000008000000000000100000000000000000000000000000000000000010000000000000000800000000000000000000000000000000000080000000000000000000000000400000000000008008000000000000000000000000000000008000000000800008040080000000000000000000800080840109001000100000451000024200000000000240000000008000000000000c040000020000020000000000010000000000100000000000000200000000001000800020000008000,0x20000000000000028040000000900210200000080400000000000000000000000000004001000090100000000c00200000000000800000310800200004000020000000800000000000d0000800400000008000000a00002000008000000008000000080000000010080000400001008040000000080002000000000000000000000000022084000000000000100000000800000000044800000000000000000002000000040000000100200000000000800050008020000104000480000000000000000008000000010000500000000080000000000400000002000800000200000000000000000008080000000080001001000000000000000000000000011000002820000000010004801800004000a84080002000180000000010000000000100000100000000000000000004000008000000000002,0x400000000000000000000000000000000000000000000001200000000001000000200000000001000000000000000000000200000000000000000020000000808000000100080000100400000000000000040000080000002000000020000000000000000040000000000010000004000081000000000200000060000000000000200082000000400080000000401000000820000000000008000000000000000000000000000000028000008000080000000000000000020080002080008000000000800000400004000004000000000080000002208000000000000000009000000000200000000100028800000000000000002000000c00000000000014000000000000100000000000000000000000008480000000002⟩⟩

private def row55_0 : RowInfo :=
⟨0x1000,0x500,0x8000,0xee,17,⟨0,0xa200910010400000000208295c120000000001021200080040820110232002c040100002020100020000000000131341000482808180008401018200800124840000000000000042808008200000080c004848000000000000880800102000200002000001003000000892090100300200001180802080cc46080200080101241010088000010000000000000000000000001000000000000080000000000000200000000002801008000000001000081000082420080600000000000000000000020000120000000000000500210080000c90200002002000000040000001020020246000000680024000c0000010001000003010000001000000000000000002000000000010100000000000000000000000000000800100200000000000400000200000001028000080000000000000000000000000000000000000000000,0x20041000b04900221502820ea6f80002001002001010208280048000020090100001100000000048440a00020000000011018040500280002080007c3210800000000000000020400000000000888230000004000082201002410002441842020024006ac00c104200184a10880801544100818810408040004618a41f400001106801408892000000000000000200040000000004000800000010040000084000c00800000000100000020000000040020004080008040000204004000020084c8020808a04400004000080910111008600004010140080000440040010200080400002004503000000800000002100062008c80000000200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000080000000000000000000000000,0x420000000000020c0000000000800010000002000000000200a000000000000800000000000000000000000081000000020004010044042c00042914000000000000000000000000000000000000080000000000000000000000000000000400000000000040012000040c20080001040480200102001200042d28000204000c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000040000000000008080000002000000000000000000080000000000401200008000014980000000000000000400000200840080c000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000⟩⟩

private def row56_0 : RowInfo :=
⟨0x1001,0x5e0,0x8001,0xee,17,⟨0,0x100000040000500000000820301200010000088042000008030000082c08240c00000000000000000000000020000000200002000100000000004000048008098008000000000000000000000010000000000000000000010002042000000000000000000800000000010000000000004000000000820110000400000850000080000000880000000000000000000000008000000000000000000000000008001000000000000000000000000000002000000000000092100000000804000000004c00002020000000000000000011030010004000020100480010080040000200000000002240600000830421020100002105041088c000200000000084000000000000004480000000000000420000000800000004000809000011028001004000000088000000000000058000000018c06001842008000440044400073440,0x20080020a9000000000004000000000400400800200a0280000000000000000000040000000000000000000000002000060420060000070000000000020000000000000000180000000002080000000000000000080200000000000000000a42080028000000800000804002040000840013080020920714400881108800000000000000100000000001000000000100000800000000002000008000000000000000004000000000000100080100000000000000100004000080000000041011008041020000030012801000040608040800400a7a10049802800200588446006099840020314038051470a21000040000000002004000400000000000008040000000400200005000000001000004002004102280000000040c0004200408050000878208010018400809b40000000000000000020040,0x2000000000000000000000000000000000000000080004000000000001000242400000000000000000000000000000000000000000000000000000000000000000000002000000000000008000000000040000400080000000480000000001412002109404800400002000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000000008000000000000004000000000000000000000020804000000000a00800018020201140200000008020000000028041004a0000000000000000000000000000000000000000000000000000000000000000000000000000403000000000000000800100800040000030200080000d20041140000000040000400002400⟩⟩

private def row57_0 : RowInfo :=
⟨0x1008,0xd20,0x8004,0xee,17,⟨0,0x20800000000000a1000000000000000000000020004000280010d00000000000000000000000000000000000000000000000000002600248002080008000000000000000000000000000000000000000000010000000000000000000000000000040000010000000000000000102000208112400000200840000080800800090100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000001000000000000000000000000040000000000000401000000204000000000000400000000410000a000000022400008008004600224000180003430000000000000000000000000000000000000000000000000000000000000020000000000000000000000400404000080000000000000000001000018840021000000000080000010000001,0x320400000000000000000000008000400880a0030000000000000000008000000000000000000000000808a0008864e644c002000000000000000000000000000000000000000000000000000000000000000200000000000001000000000000880202080a00001011000300a204540a1984002214640481484100000000000000000000000000000000000002000000000000000000000000000000000000000000000100000000000080000000000000100030000000000010000002000800010005000000100000002012200000021008100800001208c021800000044111d04f0d39e89210429000000000000000000000000000000000000000000080000000000000000000000000000400000206800144011000008000142021002001818112030204810b040000100000480002000204,0x20000000000000000000000000000000004000000000000000000000000000000000000000000000000000200018020010020010010000000000000000000000000000000000000000000000000000080000000000000000040000000000000000000000100000001000000000000000200000880000a001408280000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000040000000000040000001000200000040000008200038800202001000004010c81090040000600402004000000000000000000000000000000000000000000000000000000000000000000100000000000001000000004000000000001000000000c080100200c24230040000000000000002000019⟩⟩

private def row58_0 : RowInfo :=
⟨0x1020,0x740,0x8100,0xfe,1,⟨0,0x800000004010100000000008000000000400000000000000000104080008150400000000000000000000000000000000000080000001000600062448c0005088000000000000000000080000000000000000000000000001400200000000002000000000000000005000000800000020000000200020008410000020a050910084a00880000000000040000080004000000000400000000000800000000000000000000000000000000000000000001800000080000000000000000000000200004000000090008400020000000000080004a040000001000800000000244100008200300020c6400004804100023548108100102000000000000004000000000000400000000000000000000100040000000000000080000000019002800040045000000000100042004000080112000b244202040000000000008000000041,0x80120200000000000000001000002000002400020020000000000000000000200000000000200000000001000800202e40000000048000000000000000000000080000000000000000000000001000100000000000002000000a00000040000000002020200000080090220000080010680000082318042289800c800000000000000000000000000000000000000004000000001000000000000000400000008000000100000000000000002000000000000000200004020000000000060000c0000080432085013008000a418010400020d183008209000084041c05210048018344a274918e30000c000000080000000000000000000800480000000000000100100040040000002000100040000000210e60344010000160608021044000000c301300008442caa540000000028400000000a19,0x1000020800005000000000000000000000000000000000000002000000000000000000000002000000000000000000000000040000000020c00002010000000000008000200080010000400100000000000000000000000000000000000000000000000000000000000000000000000200000004000000000000000000000000000000000000000000080000000000000000000000000000402110010000080004400600080008220000084000000000104111104840009898008800000000000000000000000000000000000000000000000000000020000000000001000000000400000000200002000006002000040020100200000000500220040000000000000010002001⟩⟩

private def row59_0 : RowInfo :=
⟨0x1028,0xf60,0x8104,0xfe,1,⟨0,0x800010404000000000000001000001000000000000800008020104000008110000000000000000020084000000210010000080000011000608022000000000880000000000400000000800000000002000002000008000014000020002000020000000000000040012000000000000000000002000200000020000208000100080000800000000000000000000001000000000400000040000000000000040000000000000000000000000000000011000000080002000000000c000000000000000000000900000000200000004000000042000000000080000000000040100008200100020440000008000000235000080000000000000000000040000000000004000000000000002000000000400000000020000000000000190008002000410000000000000400000000000420801004004000040000000080000000001,0x1000000000208010000000001002000000100000280000040002002000000000020100000000000000100000020000000102080000220820000004800000000000000000000008000000000000000000000000110010000000402010000000000000006000000000080020c000000802000000482805400000000200040880800000001800000000004000000000020000010000000000000000000000000000000040002000000000000810800000802020000200080048000003002000400000040000010200000080020000011300000a010210000021500101860101000c021000000000018104a25090880100840000000800000080040010001021004000044000000c01080210800020020000000080000000012048002000108008004088210000000008100300000000008400000008028401042000000,0x1800020000000000000000000000000000000000000000000002000000000000000000000000200000000004800800000000040000000010000002110000000200000000040020000002000100000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000004000000000000002000000002000000020000000000400000000000400130010000080104400400002000200000000000000200100010100000000000100840000000000000000000000010008000000000000000000000000000004000000001000200000000004000000010000006013000440000004000800000400420000004000040000002000011⟩⟩

private def row60_0 : RowInfo :=
⟨0x1080,0xd40,0x8400,0xfdfe,0x201,⟨0,0x800000000000800000000000000000000000000000800002404000000000000000000000000000000000000000000000000000020000200008100800000000000000000000000000000000000000000000000000000000000000000000000000000008800000008000000000000000000004204001000000000042000000900000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400100000000000100002000100000000204000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000200000000000000000000000000002000,0x1108800000000000000000000000040882000a7900000000000000000000000200000000020000000000000000000a08100e00003b00000000000000000000000000000000000000000000000100000000000000000000000000000000001001000000001420000880260020000010102094000978060040098202000000000000000000000000000000000000000000000000000000000000000000000000000000000200000002800000000000000000000000080000000000080000000000001000000484110000001401a208420001202300060840200283040004024811910040e68a0c5153480000000000000000000000000008000000000000000008000000000008000000200000000020000048000440200001000040004400000000280002200c00512a40000000020000010005803,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000800000000008020000000001200204800002400002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000020000000100000000000000400100000000082000402000002000000002028110000040008013144c0800c104000040000000000000000000000000000000000000000000000000000000000000000000000000000400100800000008000000004000000200020a80082200980030140000000400000000002001⟩⟩

private def row61_0 : RowInfo :=
⟨0x1200,0x780,0x8100,0xee,1,⟨0,0x1048000042000008000000000000000000000000000008028a014100000000000000000000000000200008000080000020000000022208208002010008000000004000000000000010000000000000000000000000000000000000000000000000010010810001000010000000000000208002020000202040110004b000000100000000000000000000000000000000000000000000008000000000000000000000000001000000000020100000200042000000000000000004004000000000000280000000000000050200041000000000000806000000044110002200401000202008108000600005481104003000000000000000000000004000000000000000000000000000000400000000000200000002000080000001040410005000000000400100808041200810040222040000000000000000022005,0x2000000000000001a8200000000080000000000000000480200a3110000000000000000000000000000000000000200002000000000200120c0020480080000000000000000000000000000000000000000000000000000000002008000060000001000000800180000020404008040022001000205100249840394006526081000000000000008000000000000000000000000000000000000000000000000000000000200080000002000000000000802000000000000000000040800c000000000000000004000100100000001080000028020040808094b7008a0000000000040204000031005082449e08200b4000000000000000000000000000000000000000000000000010000000000000002008000000000000400814400980004800000004402a0010001000212468420040000000000080010004042,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000620000000140020000000800010802000004a0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000020000004000000000400000000000022000000000020000200010020000000040000010040001004480000640000000000000008000000000000000000000000000000000000000000000000000000000000000000200000040000000000010000000010800102302900020140000000040000800002003⟩⟩

private def row62_0 : RowInfo :=
⟨0x1208,0xfa0,0x8104,0xee,1,⟨0,0x2000000208000040000000000000000000000020000000000000208a01010000000000000000000800000002000000008001000000000802200020000200400802000000400000000000201000000000000000800000000000200000000000000000000001000041000000000000000010800000000242000020004010000400000001000000000100000000000000000000080000000008000080000000000000000000002010000000000000000000000000020080000000000000060040000002011000000000000000040180000000000000000000040008000c4110000200000000000000100000600000000100003000000000000000000000000080000000000000000000000000000000000000020000000000000080040002000410001000000000400000010001300000040222440000000080000000020001,0x5200000000000800000200000000004060c08000000000000004000000000000002000020002000000000000000020452000020000000000000000204000000000000020000200000010080010000020000002200000420000005010000000100a000000010000c000000300020500020982000000640609000000000000000800000000000000000000020402200000000000000000000001000000020000080051000000000104000200000000000000000024080000000090000000000080000001200000004800200200200048080408101880000000000100000000401004000009e082008240010000000000000000010001000000000000000000000000010000000000000000080000008000040001440010000000000000400020000001020200048002040000100000080000404000,0x800000002000020100000000000000000000010000000000080000000000000000200000000000000000000000000000000000000000200040000080000001200000005400000c0000800000800000000a0010000000000000200000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000240000000000000000000000000000000030002000004000000082000000010020000000040100010800002004000000000000000000000008000000000000000000000000400000001000004000000000000000000000000000001000000000000000018000000000000100200000038040000000000000000000001⟩⟩

private def row63_0 : RowInfo :=
⟨0x1280,0xfc0,0x8410,0xfdfe,0x201,⟨0,0x200000000000000000000800000000000000000000000000400000000000000002000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108100000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000002000001000000008100000000004000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000,0x100000000000080000000000000044000000a200000000000000000080400000000000002000020000000000000000000040020000080000000000000000000010000000000000000010000010002420000000000000000008000000000004000000000000000000000002000003000208800080002004000000000000000000000000000000000000001000000004040000000000000000000000000000080000002000001000000000000400000000000000002010090000000000000000000100010000000000000000020084080801000080200810000000000000000100000004408000003400000000000000000000000000000000400000000000000001000000000000000200000000000000000080040008002400000000400080000080020002000030040000000000000010000003,0x8000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000001000080080400000000000000000000000000000000000000002108000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200040000000000000080002000000040000100000000000000000001002008000400004000040000002000002008000200000000000001002000000000000804000000200c100000840000000000000000000000000000000000000000000000000000000000000000000000000000000000200000250000000000010000000000000002002800130140000000400000800002001⟩⟩

private def row64_0 : RowInfo :=
⟨0x1800,0xd80,0x8400,0x5fee,0x8001,⟨0,0,0x200000000400000220c00000020000000000000008000500021af900000000000000000000000000000000000000000022000800000040105000242000800000000000000000000000000000000000000000000000000000000000000000400400000002800001000020000094002100aa80100020256c840008004802402090000200000000000000000000000000000200000000140000400000000000000000020000000200000080000000040000000400400002000000100000000c0000000000040080000000804024040101400008000010400000048620000008008082c00424024001c910047685a100022a00000000000000000000000000280000000000000000010010004000080000200000000000004000206001480100010004810084400c002d000010a18061d2030000000000200000000485a,0x2000000000000000000000000000000000000000000000000000000000040011000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000200000000000000000000880400c0208800400404000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000010000000000000000000000000000000102000000000000000000400000010080002000000002000008008800088104000200000910104441007100040280000000000000001000000000000000000000000000000000000020000000000000000000000002000a00140002000004800800040060124a000000001a0401100000000000000002000010⟩⟩

private def row65_0 : RowInfo :=
⟨0x1820,0xfc0,0x8410,0x5fee,0x8001,⟨0,0,0x100200000000000000002010000008000104001a0102000800000000000000000000001000000004000000000800000040000000040000000000000088000000208000000000000000040040000000000010000001800000000c000000400000400001200000000000002200000000016c800009000800002180000000100000800000000008000000001200000000100000024000000000000000024000000600000081000000000001040020000006000000100000000000004000000000024000000044000001010040021000100000008082008008000080000000010240018000046081a500000a0000000008000900000000000028000010100000400008000004400008000002340000002000000006400148000003800080000440000005101100000040c22100000000000000000000a18,0x1000400000000000001000004200000000000000000000000100000000000000000000000000000004000004000000004430800002000000000000108000080200000000004000000000000000000000000000000000000000000000002000000000000001000000000200200400000000000200000000000000000000000000100000000000000100000000000800040000020320010000002000400202000008420000080000000000000010000040001008000080000000000000000000000000020000000002000008000000000024000000000200000420000200104880040102000104801000440020004200000000100400000000000000000080000000⟩⟩

private def row66_0 : RowInfo :=
⟨0x2000,0x900,0x8000,0xcc,17,⟨0,0x60058003000002881009674026280060402100048c1804888080306001224000040000010000000c100020a04320400c00000005202aac85d0020180228804080010a00500002004020024040001000000c084401008001104000040062011008240082007901e220880884885502420010099063000c04201040a100409a103425ca00000c400010001802010000800000000000810010341000800000100a4000630010000000000800020001001121400200000220400000000008001040000000080008000400088000000002040001000200220100000824014022104800000000e00060210000088000400803000001202100100000000040000028000000000000000000000000000000000000000000100c000002000000000004000000000000000080000a0000001000000000100000000000000000000000000,0x40023460000009a824a32900040000000021002000600060068040010110002001408005040060000000041024100010040006280080408a070b00a01084440008325000800280c000008000000000002000000000004000406100c40416601000045800850007a4810a04144470a0000a0104080049202800c12c00081b828102858ea000000040000c000200000000814006803008040022010000000002200000001000001000a000200400202810008120000100000401200000000040020008020000184200005810001420422400010000080020441000000020080000112104000009100802000082000502028d80000000000000000000004000000000000200000000000000000000000000000000000000000000000000000000000000000000000008000000008000000200000000000000000000000000,0x100000000100010080000000000000000000000000200004000000000000000000000000000000000084000000000000040001001002400040804481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020800000000000400004000000000400000000000000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001800000000000000004000004020040808000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000⟩⟩

private def row67_0 : RowInfo :=
⟨0x2001,0x9e0,0x8001,0xcc,17,⟨0,0x10000000081040020040020102a00000000000004000000000c08504e088053180000000000000000000000804210000a0000090000100840840730b0020a048a1080000000000000000000080000002000000000000000000000020000000000400000000000000100184000000100070000429000a000080450010415000008080002281102000000000000000000040000000040400000008800000000084020000000000100000001028080000000000020000400200002040000000002000480408207000000000000000000003088020404000010000000138800049000001030100454040010040004900410405a0020440020000008000000014000001000000004404000000805000110c000000204a0007010001028000012400148090003080440010020000120010920a0084221250080090c2a0880a9048121b,0x103a00000000020000000080000000000100002118000000000000000008004000000000000000000020020200006206120020006000000000000000000000000000000000000000080000000000000000000000000000000040000020000000002040084000080800b040800c2001000000402830643608840c000000000000000000020000000000000000000000002000000000000000000000000020000000000040000040000000000100000000100020010000000040808a0000200880402100000004003200024221001084c00018a600c080830004040864e08203510441c6bc0f28600bb20000000000000000040000400000000100100000000000080000400000000000001010000000000410e801403800000000c601802003002408280a20004051090000000000000000200001b,0x1002000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000080000400002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000004004000411000030000820044000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000200000000000000002000000000000010102200000000000000000000000000000000⟩⟩

private def row68_0 : RowInfo :=
⟨0x2004,0xd20,0x8004,0xcc,17,⟨0,0x90000000084000c60000000000000000000000008800c0400690800000000000000000020000000000008000000000000000000820002000c00120180000000000000000000000000000000000000000200000000020000000000000400000000000000100000004100000010400022400908044440a40d001a00331402809806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008000000000000400000000000008011000000000004000000000510082010040007010000000410000900000000000d8a6400480100810048002265120100c00000000000000010000000000000000000000000000000000000000100000000000000000000500002800114000000108048008000000011c49000800044048b440000000001400040000016,0x800100510000000000000000000000000000800002528000000000000000000000000000000100000000020600000010342000408003a0080000000000000000000000000000000000000000000000000008000000000000100000000800800000002000008000008082006020c00100080060288290962082aa01c0a000000000000000000000000000000000400000000000202000000000400000000000000000002000000006100000001000000000000000000001000000040000010000000010000002000006108000000020240020081860002180000b8000e0880240a012848ce84479b0708e000000000000000020000000080000000000000024200000010000000800090000021008400040000002c1c000000400000b00010c1074400e510024404e46600000000000000004040020c1,0x800000000000000000000000000000000000000000000000000800000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000020000000002000040004000000000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000000000000086000001008020000010000006044000000000030000840004000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000200000000000000000000000404000000082084100801040000000000000000000042⟩⟩

private def row69_0 : RowInfo :=
⟨0x2020,0xb40,0x8100,0xdc,1,⟨0,0x9001000000001006062002000200000402410000000040824c001408000000000000000000000000000200080000000000040000a04410000280000001000000000000000000000000000000000000000000000400000000002000000000000800010001a0080000001000410000000002800904244402800d001808523080a08a0600000080000000000000004000000000000000000000000000000000c000000000000200008000000000000000000000800000000c0000008400840000000804600000000000000000100502006680800000001131890005000080201018a20c46e01018300000001441225009c00000000000000000000000000000000084000028000000003000000000000000002e100844214100aa0004800040010000000840400e000c81180010014108b1400000002000002000040d4,0x80120a00000000000000000000000004000048281100000000000200000000000000000000000000020000000004010c5420040000405000000000000000000000000000000000000000000000000000000000000001000000000100004000000000200000020000000222422000040000020488010b402a2c240c820000000002000000000000000000000004000000002001004000000000000000000000000004000008000040000002000000080000004100008004000000000800121008840100004020254420000000408000401080c9811200810020b0000c00801021a000458014418050004800000000000000000000000000002000000010004002002010004000000000500000100000110002a0a0100912800204010081204041042ca300005444428213400000000004000a1102134,0x10080000000000000000000000000000000000000000000000000000000000000000004000000000000000000001000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200002080002400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000400000000000000002000000088020001008000000000000000000000001006802000840002808100404000000000000000000000000000000000000000000000000000000004000080000000000000400000000000000000002000000000020000020000004500800040000000002000000000000⟩⟩

private def row70_0 : RowInfo :=
⟨0x2024,0xf60,0x8104,0xdc,1,⟨0,0x840080000000000000020c00020002000010020000000000008000000808000000004000000800000000008000080004100020000000214008000000000000000000000100000010000000000202000000000002000600004000000000010000000a000000048000000000000000000000002040090004440080050008000210080088060000000000000800000000400000000000000000000400000200000040000040000002000000000000000000000800000000000004000000040280000000080020000000080000000080840000400000000000100100000001000000001882080480100800000000044102900c80000000000100000000000000000000000008000000000002300000100000000000001008400100002a08000000000100000000000005010c01080000054008a040000000201000000000014,0x200000000008010050000000000000010400000000000004008012000000000000000002000000000080008080400002000000401004a000000000000200000000000000000000000000000002000000000000000000000000000000000000000000008000000000220000800000001000208001002000200800109400028200c02000000000000000000000000004000000402010000000020002000000000040004000400000400040a00004100080001000000100080010004000000003040000190100004010000000220402008000040020000020001800000010000b8000c00800009200040000441800400c0000000000080000b0000800080022000000010020002002010004000010410000001000800010009008014010000400041b0000040010404e5100040044400000001a000440000800004010,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000040000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000820000000000000000022000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000000440000000000000000000000082000001008000000000001000000000001000002000000002000000400000000000000000000000000000000000000000100020000000000004000000000002000400000004000000000000000000000000020000000000004100800048000000000000000000140⟩⟩

private def row71_0 : RowInfo :=
⟨0x2040,0xd40,0x8400,0xf8dc,0x201,⟨0,0x104010040000000000022000000000000000000000000000020800022000000000000000000000000000000000000000000000000000000228100084001400000000000000000000000000008000000000000000000000000000000000000000000880010000000000008000000000008100000080000440018c0140000024004000004000000000000000000000000000000400000020000000001000000000400000000000000000000000000000000000000000000000000000000000c00800000000000011000080000011200600000000500000000004000082000088000008000042204000080000003642026208140000000000000000000000040000000000000804000e0000000000000000000440000000000001002800104010000800008800000008020c0000000008004a2000000100000000010004044,0x10000000000000230000000000000000000010040004809000825200000000000000400000000000000400800000000000100000012400024000440184000000000000000000000000000000000000000000000000000000000600000000000200000100000400000200042080000000042000813010010004000a1a000008444e2000000000000000000000000000000000000000000000000000002000000000000002000060000000000002000000200000000000080002005000008004000020008242010000000400004000220004a2080004011000086528200002280181000600504000c0c4010480002220040000000000000000000000000000000000000000000000010014000810100000000022208110000200010c010080004021000b050700018c720022a4060c389800800000001000101010cc,0x2000240000001000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000008080000000022000000000000000000000000000000004000000000000000000800000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000008000001000000000010801002084000010000a100084800428000800200000000000000000000000000000000000000000000000000000000000081000000000000000000000000000000000400000020804000000101022040a0000000000000000000000000080⟩⟩

private def row72_0 : RowInfo :=
⟨0x2200,0xb80,0x8100,0xcc,1,⟨0,0x14d0020000002020000000000000000000000000000800c04806400000000000000000000000000020000000000000001000000206200800000009400000000000000000000000000000000000008000800000000000200000000000000000a8000000500100080006000000100401000000100840202200c0000086d004080100000000000000000000000008001000000000400800000000000000000000000000000000000000000000000000200800400000000001000000000c00800400001000000000040000010000401000000a21000000240000056010008000040040822808808100000823613124001000000000000000000000000000000000004080000000a0000000000000000000010000000000040002800004021400900002800001041011a40302ca00c02590440000000000400440022045,0x2000022810000000000000000000000000080900002428000000000000000000000000000000008000040000200000010240a0240801fa040000000000000100000000000000000000000008000000000001800000000040000000200008000002005a804388400008001020808a40021100020008290a2c0222800082000000000040100000000000000000000000010000000000000000000000000000002000020000000000012100008040114000010040000004020000c0004002000000001400200002200000120000000000004081089107004308000022540e00808f221100488200061946097000000000800001001080000000000000000000000000000000000000000000000400000a00030000200c104000c040006000000240510010a430002204a0c000400000100000004001065c1,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000002008000000000002000000000000000000000000000000000000000000000000000000000000000000000100000000800000000000000000000000000000000000020000000000000000002000200000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004008000000000200000000000000000000000000000220000000000010000000000200000000004002104000a0004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000002200100000140000000000000000000000⟩⟩

private def row73_0 : RowInfo :=
⟨0x2204,0xfa0,0x8104,0xcc,1,⟨0,0x8000000000200000000000000000002000000000080880000400000080000020000000020000200000000000000000100000000000000400800000000000000000000000000000000000000000000000000000000000000000010000000088000000100000000006000000000400200000100800202000900000060008080000000008000000000000000000000000000000000000000004000000000000000000000000000000200020000040200a00c00000008000000000000400000020000000000004000000000000400000000008000000200000010010000040000040800000008100000020001120000000000000000000000000008000000000000004000000000000020000000000020000000000004000020001040008000000000000200004010402000800000000040000000000000040000001,0x280200001000000000000010400000000000090000042800000000000000000000000000000000000000000000000000004080040800200000000000000000000000000000000000000000080000004000008000000004000100002800800000020003000008000008000100800840000000000008280820000200000002000000000000001000000000000000800001040000000000000000000020000000280000010000000001210000800401000001000001040412100000204000811000000c0000000020000052000400000002000000810600930c0000a0004a080004022000088a0002110400a000000000800080000080010100000000000020020000000000000000000000000401000c00030410002c10010000004040000008c9000100a01000040080000000000010000002400002081,0x200800000000000000000000000004000000400000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000002000000004020000000200000000000000000000000000000000000002000000000000000000008000000000000020000000000000000000000000001000000000420000000001000000000000000000000000000000000000010000000000000000008000000000000000000000000000000800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000400000000000004000000002000000000040000000000000000000000⟩⟩

private def row74_0 : RowInfo :=
⟨0x2240,0xfc0,0x8410,0xf8dc,0x201,⟨0,0x400008000000000000000000000000000000000000000000080000200000000200000000000000000000008000000000000000000000020000000000000000000000000000000000000000000000000000008000000000000000000000000000080000000000000000002000000000800000000000000000080000000000000000000000000000000000000000000000000400000000000000001000000000000000000000000000000000000004000000000000000000000000000000400800000000000011000000000010000600000000000000000000000008000000000000000000000000000000003400000000000000000000000000000400000000000000000004000c00000000000000000004400000000000000028000000000008000000000200000200000008000000400000000000000000000000000,0x2002000000000008000002000000000000900002020000000000000000000000000000000001000000000010000000240002400040004000000000000000000000000000000000000000000000000000100000000000000000000000000000040400040000000000000000000000210000000000400000000800020000000000040000000000010000000008001008000002208000000000000001100002000401840000000002000000000100000018000000000000008c04040020000200010000000000000000200000020000040010001020080000000001040000005000000000000000002000000002000000000040000000000000080000000000000000000000000000100080408002200030000200000400000001062000000001000108420000a0020c10080000010002000010124080,0x1000000000000000000000000000000000000010000000080000000000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000400000000000020000000000000000000000000002002020000000000000000000000000000000400210408080000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000000000000002204000000100000000000000000000080⟩⟩

private def row75_0 : RowInfo :=
⟨0x2400,0xd80,0x8400,0xfcc,0x8001,⟨0,0,0x4000000002001016800000000000000000000040000800000025200000000000200000000000000000000000000000008000000102c020102844201000000000000000000000008000000000000000800000000000000000000000000200040100008000000000100004000000000440408c0000000010100031a22100020014000000000000000000000000000000000000000000000000020000000200000080000000000008000400000000020000000000000000020000018010000200000000800028020000004000050400001408000a000011084801404090032080040205201028340c0140044198500804000000000000000010000000000000000000000000000000800100400000800000000010000040003000b82000080000004681800052400cac00020009410092c0000000002400022002107,0x1800000200800200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000800000000000000000000001200020000000200022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000002000000020000000000001000010000022000000001004820c00c60040800180080000000000000000000000000000000000000000000000000000000000000080000000000000400000000000001000400000000000420000000000000400001040000000002000000000040⟩⟩

private def row76_0 : RowInfo :=
⟨0x2420,0xfc0,0x8410,0xfcc,0x8001,⟨0,0,0x1006000000100000000000000040040000c820000000000000020000800201000000200000000002000400020401000020100000001000000002000000000000008000000000000000000010000000000000000080000000040100000900208000100004000000000404400400080000000000212800000000040000000000000000200000000000000000000000000000000200000000000800008000000400088004400040010001000020000a0000020000038000000800000000800008020000000000050c000000080002000012884801000090012080000005200028040001001440805180060040000004000100100000000000800000001000000000618001004001100000000000110000410014008901008000400010810000400408c40000000100009240000000000000023000104,0x2000180000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000000000000000080000000000004000000000000002200000200000000000000000000000000000000000000000000000010000000004000000000000000000000000040000040000000000000400000000000000000000100000000000000000000000000000000000200200008c020000008000000000000020000000001000800000840000800100080000000000000000000000000000000000000000000000000000000000000080000000000000400000000080000000400006004000020000000000004400000040000000002000000000040⟩⟩

private def row77_0 : RowInfo :=
⟨0x4000,0x600,0x8000,34,17,⟨0,0x12030020002020008832496022370240000d713012000020400010d40b000288000024090940002080002028024130030e0600c000002800818980040859a40407040400001e09480080002012000c0000000100240000409844a04080011130108b2800000000148000608909062112200102519360846414830240080209a11252f6880249c00000000024000005400701280001001000021008000418210080801000818004000480000090005002041431040004000488020000000001040102200302008000200008b1820040200001028224402400200080800000200a004021020400260252400000000d1080a000003210402000000000000000002000000001000000100000200040002000010000040000900110200000000008000000000000000028000000000220000002000100000000000000000000000000,0x90000000018000a188000000080000000104081004600080600800800000000010010000008000008000241008000000040001200812015300801000000000004004001000c04000000001800002020000040100000000220004600100013604000081100400200000000120800000000060060000008441200008080400460002000000000000000000800000000000000000000000002000000010040005000000010000002400000000400000000000004002020420200000008004000840020102100000002000000000008000000000084020401400000200000000002004000001000822000080000000020080000000000000000000000000000000000000000108010000000000000000000000000000000000000000000040000000000000000008000000000000800000000000000000000000000000,0⟩⟩

private def row78_0 : RowInfo :=
⟨0x4001,0x6e0,0x8001,34,17,⟨0,0x8245402000200000a220000000000000200040000008444c600a50980000000000000000200000800010000000000000000000001404008408082698100000000000000000040000000000000000000000000010020002000000000000000000200000000050200000810002000042300008112184780500800006288800122002000010004000000002000008000000004010000048000020008800208200000001000001000200000802020080000000081000000000a00008020a0cc00080010000000000000000010000080204000000000000011008000401000000301002340800116c0006002400c058101040120000020220e000110000001000800800400000400005009004000000110020210080802000001040083040034015080000010400240108090120a08c022140001300a20a09844904a3083,0x1018000000000000000000000000040000000000000000000000000000080000000000001000000000000002000000041000202060000000000000000000000020000000000000000800400000000000000000000000000000010000200000010000000080000020042402800a20000000000820600000201400000000000000000000004080000000000200000000400000000000000000000000000000000000040044080000000000000400000000000080000000000040000000002000004030000000000021080208002050048020012000040082002400000004060a012504de800608400000000000000000100000000040000000002000018002000008000000000000000002300280000000000020000018100200200620042002a02808090020042080010000000000008028200001a,0⟩⟩

private def row79_0 : RowInfo :=
⟨0x4008,0xe20,0x8004,34,17,⟨0,0x105400000000242a14000000000000000000000300000488404f4500000000000000000008000000002000000000000020000000c485404080000900840000000000000000000000000800000000000000000000000000000c00000020000002080000a00240410000020400000602010428120062220000c004820712608080e000000000000001000000000000000000000000000040000080000000000000000000000000000000000000a200000100000000011080000000000080800900000400140208001000110280500400000040810284000008114422000042000140a2034940a304a10c01440047e49500000000000000000008000000000000000000500010200000008000010841000200a080002000000200a0800240800210200c4488153005104101003880ca21a400000000000000301025c0,0x1008000000000000000000002000000800804880080000000000000000000000000000008000000000000000000100a4042c000271000000000000000000000000000000000000000080000000000000000000000000001000000000000000010000000080100000002080002004200840020400200040005402200000000000000000000000000000000000000000000080000000000000000000000000020000000000000000000000100000000000000000000800500400000000002010040014000000000000200000002a08000020a4010000208020020d000000020412198ad21044808260080000000000000000000000000000000000000000000000000000020000000000000002400000002000000002000000c00000000400420008000002286100801040000000000000080000900,0⟩⟩

private def row80_0 : RowInfo :=
⟨0x4010,0x740,0x8100,50,1,⟨0,0x304000000000028230000000000800100000000040004400004c9000000000000000000000000000000000000001000200002440200084000020880080000000000000000000000000000000000000000000000000020000400000000000000000000000102080204000400000040930000100040420000c0008100310000000c8000000000000000000000000000000000000000000000000000000080000000000000000000000000000010000000000000000000800000000000000000000000000040000100000002004010000000600020042000004100400000000302600028491081052008231d00c5243100000000000000000000000000000000000000000000000000000000000000000000080000009400020001040200000000000a5000045011041230801a408121240000000000000002004c12,0x100000000000000000000000000000004240c0000000000000000000000000000000000000000000000000000000000214000409000000000000000000000000000000000000002000000000000000000000000000001000000000000000000000010012200000000804000000100000020002008000225040200000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000800000000000000100100000000000000010000000000000000020200000000042008100a400000000800220011020441004021509c68044884180400000000000000000000000000000000100000000000000000000000200000000001000400000002004000000002000400100000080020008000100002900000000000000000000200010042,0⟩⟩

private def row81_0 : RowInfo :=
⟨0x4018,0xf60,0x8104,50,1,⟨0,0x400040000000000002800000000100080030000000100004040000441000000000000000000080000000000000000000000200000400400000400000800040000000000000000000000100000000000000000000000000200000400000000000000080000000100400200200000000000110000000440020000c0008004100000000000000000000001080200000000000000000000000002000000000000000000000000000000000000000400120000000010000000048101100000000080080000000000400000000001028000200408000080000000000060000000040000014080000080000020080144040104110000000000002000100000000000000080000000000000000000810000000000020000000000000002000200020000020000000040001001100000091800c021a40000000000000000010400,0x10000000000000000000000000000000010240c000000000000000000000000000000000800000000000000004000010000400020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000080400000020000002000000000000104020000000000000001000000000000000000000000000000000000000000000000020000002000000000000000000000000000100000000000001010010008000000000001000000000000000001020000020000a000000a401000000800000010000000004021188c20044800100000000040000000000000000800000000000000000000000000000004200008000000000400000800000002000000000c00000004000020000000080002100000008000000000000000000000,0⟩⟩

private def row82_0 : RowInfo :=
⟨0x4080,0xe40,0x8400,0x7032,0x8001,⟨0,0x800000000000804000000002000000008000201c00c80002244000000000000000000000000002000002000000002202000040004080088000001800000000000000000000000000080000000000000000000000000000000000000400000000104200000800800000044010040000000040004622000800080940016800004800000000000000000000080000000000000000000000000000000000000000000400000000040010020004200000802000028000000010000000000200428004000000004000000000200400480000804000004010008416001000000028001c00048900102000ae241804200a200000000040000080020000000001000000000000800000000200000000000000000000020001002460000000000000000200000200010810002018200408410200000000000004400022000,0x108800000000000000000000000000800004000000000000000000000000000000000000000820000000000100101000504002038140000000000000000000000000000000000000000000000000000000000000000000100000000000040030000000000000000100400000200100000020802d0004006344020000000000000000000000000000000000000000040000000000000000000000000000000000000002000000000000010001000200000000000010010000000000000001000400000000001000020000800a200400100200008052008000605102044000a1101854080820881c0084000000000000000000000000000000000000000000000000000020000008000002000000001202300800020800000400046002400406020008812200c20040040000000000080000000000,0⟩⟩

private def row83_0 : RowInfo :=
⟨0x4100,0x780,0x8100,34,1,⟨0,0xc100000000024010100000000204000000000020000508818200c8000000000000000000000000000000020000002000030000040844040900424000400000000000000000000000000a000000000000000000000100000080000081000000000012080020040010e000440010204002028040106600000c185808281608000400100000000000000000000000000000000000032000000000000000040000001100000000160800120000061100000220050800010000000028000000806088004000442008418000182a0411c40000400000204000020d044220004008100628040025420062042810480476088000100000104001000040000000000000000206024100000008000000430010100003d8012001000c6000084100008009200401100610015863001829080cc102410002000020008001029c3,0x1000010000000000000020004000600002000000000020000000000000000000000000080040000080000200400012010014041c000041100000000000000000000000000000000000000000000000000000000000000000000000000080000000030100800c80060020002080000004200c0400080240000003240020000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000008000000000a00000400000000000000200000100000004000000000020000008200020220040012025000001710022040d402000000081218c8400c00090c0024000000000000000000080000200000000000000000000000000020004000100000000000440002000000022002000402001002440404028410102204880800140000000000000080000880,0⟩⟩

private def row84_0 : RowInfo :=
⟨0x4108,0xfa0,0x8104,34,1,⟨0,0x8000000510000000002400000000000000400000000002080008880000040000000000080000000000000000000020000002002000000024844040800404000000000000000000000000000002000000000000000000000040000008800008100000080000208002004001000004440404002000280001022000000004000200008000000000000000000000000200100000030008000000012000001000000800020000000000000040802020100013000000200010800810004000008200000800008804000c42008210002102a0402400000040000004000000504422000000008040004002442004000800040043648800000000090400100004000000000000000000403010000000800000880001000200258013001000420004800008000012000001004010050400010484800800240000000440000000102180,0x4000000100000000000000020000000200002000100000028000000000000000000000040000040000080004200400004010004043c000241000000000000000000004100000000000000000000000000000000008000000000001000000080000000030040000800040020002080180000200800020000400000000400200000000000000000000000000000000400000000010080000000000010000000002000000200000000000000000040000000008000090000080000000002000001000018040010000000000000000000002a0000002024000000710030000d8000000400000082800040009240804000000000000000000000000220000000000000000008000000020000000900200000400440002000000002002000440800000000400008000102204000800040000000000000000000800,0⟩⟩

private def row85_0 : RowInfo :=
⟨0x4180,0xfc0,0x8410,0x7032,0x8001,⟨0,0x4000080000000000200000000100002000000008080200000080082000000000000020000000000000002000000000000000202000000004000000000000000000000000000000000000100a80000000000000000000000000000000000000000000000100000000000000000000010000000000000000400000800080800000000000000000000800000000000000000000000200000000000000100000000000000000000000000040000000004200000002000020000000400002000000000400008000000000000800000000400480000400000000000000400000000000000000800000100002000080000040000000000000040000008000000010001000000000000400000000204000000000000000100000001000060000000000080000000400000010010000010200008410200000000000000000022000,0x100000000000000000000000480000000200080000002000000000020000000000000008000000008000000000001001000006080000011000000000000000000200000000000000000000000000000000000000800000000000000000080000000300008000000000000020001000000000040209024000400004000000000000040000000000000000000004000000000000000000808000000000001000000001000000000000000000400001000060000000000000000000020000000000120440000000000000000000002022004000002000000020080000044020000000010100000080008040004000000000000000000000000200000000000000000000000000020004000800008000000001202100800020802000002044002400404020000002600800000040000000000000000000000,0⟩⟩

private def row86_0 : RowInfo :=
⟨0x4800,0xe80,0x8400,0x522,0x201,⟨0,0x880000000802021200000000008002000400000050c000000e0c8000000000000000000000000000000000000000100030020000040040908064800800000200000800000000000000000000000104000080800080400000000000201000000004008104204100000110000000141024000000206000088300021421010080c1800000100000080000000000000000000000000000410000000000000000200030000000020000804002001001100002c0400000000080000000200098020c004449180000009000210080402000004044100000040410802008000000008720202b0100a307804223c401010096000000000000001000000001208802000008000000000800008000000030410200000800c0010001020071040040810010004800309100940062001472204c20a9000844000000e426101820,0x100800000000000000000000000000800c248c000000000000000000000000000000840800002000000c00202000130110400050910008000000000100000000000000000000020000000000000000000000002000000104028008000000001000000040a180400104800002820300406900500200000257402000000000000000000000000000000000000004000000000000000020000000000000000000200000000080000100000100001008000000000000000000400040000002002000200800000000000002000000840401100842000002008102003e00024000da109022210c08001800a00000000000010000000000000280001000000000000000000000000000000000010000001014040002000880100420001250020400040004101004141248011000040000420000000008d0,0⟩⟩

private def row87_0 : RowInfo :=
⟨0x4810,0xfc0,0x8410,0x522,0x201,⟨0,0x1000020000000000000002000000000080010000000000008000000c8000000000000002002000000040000000000000221000100200020000000200208000000400000000000000004000000000100100000000000000000000004000000010000000000000000048000000000000000480040010002000000000000004000000000000000090501000000000000000004000000020102040008000000100004000012000000000000080000020000002002000604000000400004000000000000400004918000000100000008040000000000000000004000080000000000000010020220000c40502000040000000100000020000000060400200100008200a0008000000000004100011000020400000600000c00020420200010000408400000008001089009000220000700148002a000a050010000026004820,0x4000010010000000000000000006040000000000042408000000000000000000100000000000000800000000000000000000010001400010a0400000000000000020000100000000100000080000000000000000000000000000000000800000000000000000004023404000040800000003000008024000000000000000000000020200000000000000000200000000040000000000001040000000080022000001000000000000000000000000104018080008802001000002400040400800000100000000000000000000020000008000003008420000010001220014000050004200902020000000180400000000000000000000000000008000100000000204020000000000200000080001000000000004004200280810004800100000000000000030180000180000000000000002000000010000,0⟩⟩

private def row88_0 : RowInfo :=
⟨0x6000,0xf00,0x9000,0x66,0x99,⟨0,0x90000020000000020000000000000000000000000000000004808000000000000000000000004000000000000000000010000008004800000045800800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000220000000001220010010000a000100000040000008000000002000000000000000000000000008000000000000000000000000000000000000000000000404000000002000000000010090000042000004000000000000000000100000000100000008000200000402000000002400020c0002004000000060014000000000000000200000002000000001000000100800020000010c8010080001800000000280000400001000000000001004009002000008002000000000000000000211002000402000080,0x100018180000000000000000000000000000010000000000000000000000000000000000080210000000000000000001003410000805ea1000000000000000000000000000000000000000000000000000000020002000000000004800000000000000000000020a0000046c02a008200000061008002000000220000000040000000000000000000000000000000000004000000000000000000000000000000000000000400000000000000000000000020040a1020000000004004200022000004020000000000031280000000010849000002028000080302404002000162d1124854e800608502002000000000000100050020000000000000420818002000008000000010020000000340080000000000020000010101200080600002000202808880020042080010000000000208008200008a,0⟩⟩

private def row89_0 : RowInfo :=
⟨0x6001,0xfe0,0x9001,0x66,0x99,⟨0,0,0x120010180000000000000000000000000000000008000800008000000000000800400400000200000000002080020000000410002000600000001000000000000000200001000000000008000008000000000000000000000000000000002000000000000000000000000024008808200000000000003000000000000000000000000000000240840040000000000000004000000000000000000100000000000000000400c40080000000000000000000000000a1010000000040000200022002000020000000000031080008000010048000002000000082000400002000020001040046800608400000000100000000100004000040000000012000018000100008000000000000000000300200000000000020000818100210004600002002a02008880020000000010000400000008008200000a,0⟩⟩

private def row90_0 : RowInfo :=
⟨0x8000,0xa00,0x8000,0,17,⟨0xe8800a192e020881080111910400a50240d1432040008a3481213140520c0000108404b40082400000061800a004040040502c501a0021d211900021854280003000000000000008000002000000000010000002001002000080004000000000004000000001042000000000000000000002002000000000000000008000124000002162200000001000000000000000000000001000008000040000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000008000000008040000000000001000000000000000000000008002080000000000000000000000000000000040000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10004000280001040270101b02040000300050000048006240420d208a400103400010000040804408000000907023510142a00004200a020180203024280160100200020a020002331267b08a09010d000d008080400880100040948000428000006920080100a00508000000004e0284802890e4000c4720b114188264225020002204008400010000000000000040000800000384002010040000c30004880200400080022080000000100100240080001204000020010860000800101100002002000000010a000a00402000000020502320002000021000000060201041000810a40980202100010c1000d00003800100020000000000000000000000000000000000000100000000000000000000000000000000000000800000000000000000400001008000080000220000002000000000000000000000000000000,0,0⟩⟩

private def row91_0 : RowInfo :=
⟨0x8001,0xae0,0x8001,0,17,⟨0x3000b5000044500080115164241700000040810a1608a040008050900a902cc40004000020000008840100000090110104100c00010090404108044002921d25841c000000000000000000000000440000000100104028000110014000020c220002a04000006000800080000902015050021180004034c44208200000143022528090041cc940000000000020000010000010000000000000000000000020000000000001800001000000000004000a0000100040900000000008000000109000001008000002108001120000a10a00000180200806000000000005200020021020a02010182230a04000a0004c200029000088180000000001000020000081028000d0000000100000000000001000080400000000029140200800100018000000300430010048000000000002000000000000200000000000000002000000,0x1000000001400000001010020c80000000008020006440010a0009018c004020000000000000000100010040000040480104000000400000008100141800260a000000010000080000090000043000020a004000000010100200000000800802400002002000800000084109010000053200000408841100042908041100022000400540820600004000000002200008000008124008084080000801140000000070108426810400006402000000000410000018040101004080030042000612084028840260200000c0040244200000010400850000100c00000380940120005000000004440000006c204c0824508009125004000001000000000000008400000000000120b00010000902000080400000822225000000084c4128562010b8098014044820006440404048080300604de42090400840000801008800100d3,0,0⟩⟩

private def row92_0 : RowInfo :=
⟨0x8004,0xe20,0x8004,0,17,⟨0x3002150002a35400004002097e2100000000000040a0418200008174a388e719800000000000000004080000000001400410008001805084b3c020429209b80987280000000000000000000004000000000020000000000001080000008030000000000000202000000040880008402000010008802690025244446204400181c4f3c980b955c0000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000008002904600082200000080000000000011020000888208000000080002408040014280002209023241888000010160001425042103a790000000000000000000000000000000000000000000000000000000000000000000000000000000020020404014000080000008100020010001020012000620c00000000000000010403000,0x1000000020004004002000131800000010000000002000230202000b0068c108000000000200004002004000001000811486000224a0081201029c3124082082140000000000000000000000000100000040000000000010000000020000200040001024410008000040010044004210380048004840b02d04c09d0490cc208280c027519006000000000000000000000000000000000000000000000000040000000000000000020000004000805040000000000000040000000103002200090044008606004001000004004480400000440000320810a85085104004810802808320a003200100100103158400c04483d1f00c00400000000010000000004000000000041000000000000800400005000000800010044000000000004001221c004280008201844040c008190302416560008100000000088400002000804,0,0⟩⟩

private def row93_0 : RowInfo :=
⟨0x8010,0xb40,0x8100,16,1,⟨0,0x1004000000000020a00000000000000004020010000000400000100000000000000000000004000000000000100008000800000010004000800049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000000000000000211000000010c0000001000000455408200000000000000000000000000000000000000000000000000000000000000000000000000008000000000000400000000000000000000000000000020420000000000000000000000000018000000000080000401000480000000800006004000200008900406084005a04060884000000000000000000000000000000000000000000000000000000000000800001002000000002000000000048000002050000000404020190800204420048000000000008000041010892,0,0⟩⟩

private def row94_0 : RowInfo :=
⟨0x8014,0xf60,0x8104,16,1,⟨0,0x400000000000000000001000000201002001000000000000010000000004000040800000800000000000008000c0008000000102040100000090000000000000004000000000000000000000000000000000000100000000000010000000040400800000410000802010000040000000900000000104000800100000040000000000000000004000000000000000000000000000000000000000000000000000000000000000a000000000000200000000000800000000000800204000400000000000000002010040000000000000000080100400000500000000000000004000000000100480000004004020080000000004000000800000000000000000001800000000000000000000000000000000000000200000000100042002000040000040004000400120000420000000000000008001001000800,0,0⟩⟩

private def row95_0 : RowInfo :=
⟨0x8040,0xe40,0x8400,0x2010,0x8001,⟨0,0x400000000000000000000200000000000000001000004000000102000108000000000000000000008004000002000000000000000000010202000800202b00000000001000000000000000000000000000000000400000000000200040000000000400000804000000000000040010000000004200200040004001012040204000015a02000000000000000000000000020000000008000000000000002000004000000020000400004000000040000000000000040020002040008000002800040040000001001000001080440000200200101000a012000000408080008980000200840041000683008248800322c0600400000000000010000400008080000001002000000200000000000000200000000010004000000001061011021000000420848400c0428804c80080000800a02000000000002408202000846,0,0⟩⟩

private def row96_0 : RowInfo :=
⟨0x8100,0xb80,0x8100,0,1,⟨0x21806008350020200054b7d3300000400008840004242011684430eca398980000000020000000d000002000122090246001104017ac202c66002824a568884340000000000000000000004000902040008000120000101a4002010800400108404081920040000204008010e70600001242a8361012b5044c26228c10981c9f3f8a2014d00000000010000000000000000000400000002800000000000002400000004044000000000000012000802200824000201040002000800048080046810044030049000818805800815aa041028662e96200000c086480004404290258a050670614c4b510005600911bba0c485253808000000004000000002000000400000000000800000000000031100080002800080004840000005a0094004500004800018c0521130104d7730d03bc4bfa10400000000000140820544d4,0x440000000400000a20011168000000800004000004000000004294008800800000000000001010000400000000880048620000000001400031021342026090400000000004000000000000000000000000200000000104002010240806004040050444100000500000240020004942a0000202442806c04681c4682800160804003311820000a00000000001002100000000000000000000000000200410400000080000000002004c03000c0400000080000000010101022108000a0001b09100080024201200818100c008040000102020c300800a04a01014011812007818121140565004014020315c59c90c20ac0d0420000000000800102200080008000400020000000009008000040804000000288001004201040e8415a201408152000c00003802460420804d98302082c65a011480000000024800008100d4,0,0⟩⟩

private def row97_0 : RowInfo :=
⟨0x8104,0xfa0,0x8104,0,1,⟨0x80221006000250420a12040b7c202000000008804a800000010082410288310902200000120000020598000b044120100a060251040170c292c62000804852888420c080004051000080000424100902000860040090080100822a2210e41000108000002028040040404208020c10200011006a8112002b5044862228c01881c873c000014504420008002401184800000400500000000040c8000200010020265108000400c0201000000820020004109800a40006290000030089000088025448a400023010800000080102009522000808c2080000c0000292488024104280010a010630c0080010000160001033000005250090000000000004000000000000000088440000000220000410010000000004000880080800048000800240041400000002829050043000204132d11b608681400800000088c98002404444,0x8004000000404200a200111000004888200048043000000000040008288000000000000320054002084100000808841487200000000010000210212400208100000000040801000800000800400000004440a808250010002201024000200040001024410008150c00804000010014280000200040802d0440104280810110804001111000800020200000200000008400500000000100408000400000400420000800000080002002c0004480400800000081002014000222008200310089001050800602500100000004108040400004002010082020400100c0008180028081200003000000100203154500804002c0d00000000048000000002000000000200000000000000080000800c0000400000082001004600040480008000202152000800002210420400000190b00012420001100000000082480002000004,0,0⟩⟩

private def row98_0 : RowInfo :=
⟨0x8140,0xfc0,0x8410,0x2010,0x8001,⟨0,0x400000004000000000000200000000800000001040000000002100000008000080000000000000000000000800000004000000000000000208010000220800000000041000000000000000000000000000000000400002000000000040020000000400000804000000000001040002000000004210200000004000010100000000011800000000000004000000000404004000200a0000000002000001200000081000002000000000001000400000000000000000100000004000810000280004000400402000100000108040400000000c102000a0020000001000800001800000001400400000030080008002000000000040040800801000040000008008000110040000020020000000000000000000001000c00000000110001002101000000100840040420804c80000000800a00000000000002400002000044,0,0⟩⟩

private def row99_0 : RowInfo :=
⟨0x8400,0xe80,0x8400,0,0x201,⟨0x1000a1004c748c0284000a2e0b6400000010200017202028020bdd4ce02a26c4000000000408000080040008202200030200811006b02026ce45e75e6e88c085418c02000104000200084400201000200000000000800880d0400c20020421311082400108001504928590c1080f7216640115cb32a0849446c5663296d48c8096217e888904c0010005000000003200011810000004100002088100000048841080c400010400400011002000010138003632200020d2840802940001140f222c06200b19204200e04280890804118ae0c4b4442c0061196a0523401861611d80a605738763c668499483c6010a67e595a320b7002141010022201c111400c0810040008040941004002050034284010900000243046b118b63d0130680030482380052080090346142d495d633438a0ac4c536e401788246e1104c500f7843,0x200404000100800500e80000000008000000001400004000842000020000000000201310004040000000000180280000020c0021400009626300000f0100004010000284400040000000002100020220080002040001000001400244800000000002500100840420a020000a6080c0830280428042110910010080082200020209020000000002400004000000000000000000001000400000200000080000000000004302000024004000840000000014001000080004280042405010000200000028100200a04400100000020601108000820a242c4912484802846280032320c0420040201a22149aec005aa0200c8000000000000000000001040022800402000100010000000000002000020800800a402000401202200e0200800000210611500000000e424310812204440010000004000000000080000948,0,0⟩⟩

private def row100_0 : RowInfo :=
⟨0x8410,0xfc0,0x8410,0,0x201,⟨0x2041a0440818880004400a240a0005a10020214012200c0c0200cc48c00822404090a6230d21002282060068a4220a4028008100802020008e65650824008000000812020006186200080c0014100aac0040008104180000f044462040058011100a4800880001163a9980010806121464010cd1102080184c01460284c080c0862164080000c001084108848000004a418d0000094c1f01022d8829c21ddba400080002000204100831102040203130105652202b4a84942020c000440407042c0688072388800401100401080101810064b480240c6d30080121000069a01800a040f31123c008491481460102876591412034030280002480080480a04000d0001200000094104c00e01043616400080010024714b900262011014e8080448608089000200430210090a5168103820e04c534a020081086c0048850022843,0x100000001000000100800100808000000008000200200c00004000400000020000101040900100404000000080040000280000020800010000004060000001000208190000000110004080000800210002026000800004000010000000020002000000004040020004842000000a08a0008003000002000011080000008000000000020002002000208008000000000000000000002042100004000002000008000004100001020200082000008880000000400c01000000010c0004520000000000002000080083000040001100100000811000000200044849120048028002800023000000004020090210828400580028000000100000000080000001000000800440000008000010100000042000c200800002002000001000088800008000000004014000010004820310802204040050000000000040000040000808,0,0⟩⟩

private def row101_0 : RowInfo :=
⟨0x9000,0xf00,0x9000,0,0x99,⟨0x300005002006b80000034022341700001000508015000040008050b00dc00ecc800000008000820000000200000011400000042213001142010b8448ca935565809c000000000000000040004000048004100100004020030020050080000c0000153000020221208400804a094203524006130480443c7401a2220008179522d490011414e900000000000208000000000020000000000000000040000000008080200001911004008000200001c008240014020000000a88481002800040a000c818090c010400848350b69a01000280418a6101d6510400044485a0d0242210c0a008014a22f3b26ae405a26d00420b07459c280000000000061041000000000908400000005500580004180013120901010000600489d029290bd20039401040c3049011414998f98194c2620514f0817808ac040a4a290202c56b12e9a4,0x21400000001001010c00000000000020000000014a0409204f00c000000000000000000000000040000040100000200020c0000400818214380024ea000000000000000000000000001000020000000000000000000000000080000000004000000180000000020940000491340000040cc2890c00a018049328026000c00551ca02000000000000000000000000000200000000000101000000000000000000000000020000000000002000000000080001040020803600020200000000008000000002000000020000000000100104000000040001000084202000598200820440a120060ca01c02264080a340504640000000000000000000000000004000040000002000000000000000000002020200080001000029062020880c000040211504a4a10800288801906009c0808140004000080000080010096,0,0⟩⟩

private def row102_0 : RowInfo :=
⟨0x9001,0xfe0,0x9001,0,0x99,⟨0xa20005102405b200002118222013000a00405090150800400280509808500cc408000084a040c2c0200102005080110100000c22130010000008044042901565800905044a1c000808c40100430024c00e1400000240a0500a00944008084c020830a000000220008102a1420140004240021304004438640122000000329422500000141489111c009074130040850026222a08d2814000201220400480200181005040a081300484c803609084400a0401151200300060c05018048a0040800180180a0480046dbc63520212816a00b101882000c6110010000001009004221820a02001082233a0606800006000020a04400008402e285b159063000b843324dd22eb34a8207530d80824108010da8d30c30118a804d55029296040006c80100096043311494980b1018002640510602008002b140165191002212d308100,0x1400200001000020c00000000000020004400010a00090005004000000000000000000100010040000440080800000200400000008100041800041a000000000000000000010000043000020800000000000000020000000080000200000200200080000008400800000000300000040884010000210804110002200040014082022804000000010000080100000020000008000001290000000001007010802601040000700b00000002041000000800010000008044004000061008402980000020000040000240200400000000040020100400010080840020005000000004408000002c204800200000001050000000092000000000500384000000000004208000304058a2000000020000c1000400008001444028040010a0804010840020006080000448000000490980008040000000000000000810080,0,0⟩⟩

private def row103_0 : RowInfo :=
⟨0x10000,0xc00,0x10000,0,0xffff,⟨0x1051840000384002421aaa11111c8400040800c060002000224642012142080023402110040940d1410e0808409054498110c3200004600a120180803514000120142081900a006855011d0bb884510017082466a888543040421001924080200c64007844690180200040834b430008993e8c00244880300801218c069080036280c0037002202a0e402020800270024880001012400204c00005694105004004a000008126800420206682300580b80010000090c0111000508200014320000101144000044200003888140004004000010410812308202a48c080209021080618012080000080000004210948040004090280040000004000000000000080000008004021002000004001000040804400004200010000000000000200a00000080000000000000000000000800000200080000000000000000000000000000,0,0,0⟩⟩

private def row104_0 : RowInfo :=
⟨0x10001,0xce0,0x10002,0xff00,0xff,⟨0,0,0,0⟩⟩

private def row105_0 : RowInfo :=
⟨0x10002,0xf20,0x10002,0,0xff,⟨0x41040248201015100204a0848049000008020a020b04240c20c0406088520c1000410000001000014040441000820624003869204a04044120002be2a2aa824429200000b00088100120068000000020800100110002a00112023400080004a8000000204042428100c4842000580a0a6901868b00c04ad4520989c88012c20402c042001184680010208000000000810000840200008002140800000422000010000004080022c00301240004408060080001618a02020808210c2880494141201203284020291022001140c111008400046333410002006071593e0e4802047f0801132a2e10106167b257d49be50c60112548200400000000008001002900002001004000000802001001220004140080004aa041002200049c1c8c94001b8050002d4400301a4704060e00b830249696401b14c28000000420000081009b,0,0,0⟩⟩

private def row106_0 : RowInfo :=
⟨0x10010,0xd40,0x10200,0xfcfc,0x303,⟨0,0,0,0⟩⟩

private def row107_0 : RowInfo :=
⟨0x10020,0xe40,0x10200,0x33f0,0xc003,⟨0,0,0,0⟩⟩

private def row108_0 : RowInfo :=
⟨0x10100,0xd80,0x10200,0xc0c,0xc003,⟨0,0,0,0⟩⟩

private def row109_0 : RowInfo :=
⟨0x10120,0xfc0,0x10210,0x3c3c,0xc3c3,⟨0,0,0,0⟩⟩

private def row110_0 : RowInfo :=
⟨0x10200,0xe80,0x10200,0,0x303,⟨0xc0000c40031454004009800020a0800041080003a057f65094c420b274a5057080000010400004080c001c10000a00e9d898480c22080000421832e192a8026bb80000200401000424030220802800302000840040002c81012010004a0a0440250000026247c88850c08418c18892613b200680865c29d6e24c111ec134f03d024502455da82000000000005480000000404000000800b0810800000822001a80060eb500003300000180840b00000108008060c040024110822250208810f90285029ca040060290152004231a0474080582224103030a01a1403c575a1900b89880286add462e5422e9b9486cac097a2c164ce4041040005001100840200c00028000114009820009038220000c20204228d8004b406e00e0460211e7037a29cf016042df585e4c14a4c2cf909a0684d61aca54000000004a489a43010adf,0,0,0⟩⟩

private def row111_0 : RowInfo :=
⟨0x10210,0xfc0,0x10210,0,0xc3c3,⟨0x80000400000444004001000020a000048b000100000540001480008200200400000008000022124008001c00400080618050080020080000401012201000026090002040104020000380a040008280208024900000021489000000804b40046420000032020000880010001080000440180002800a442802600c01154024820802010045102800000200004002000000104084a4003ac080080040002120004000250180404028092040001400040604c80001005000005012860114a0083078808402c82402000210012004240a040002070232c100010801200024020800000418a00840d0021400624821086cac080a0005000000009280080100260010440802040010434910012804888008080012000810226140e601d0068215e20112290c0428021a6a4244042800c280110200d20a000400840000885000820001c5,0,0,0⟩⟩

private def data0 : Data :=
⟨[
(0xba9876543210,0x107b9ac5a928398a418820),
(0xab9876543210,0x1073d8d52d2831ca410c20),
(0xba8976543210,0x106b1ee5a9093988518820),
(0xab8976543210,0x10635cf52d0931c8510c20),
(0xba9867543210,0x107b9ac398a45a92818820),
(0xab9867543210,0x1073d8d31ca452d2810c20),
(0xba8967543210,0x106b1ee398855a90918820),
(0xab8967543210,0x10635cf31c8552d0910c20),
(0xba7698543210,0x105a8e67b9256b10418801),
(0xab7698543210,0x1052cc773d256350410c01),
(0xba6798543210,0x103996a7b8a96b08818801),
(0xab6798543210,0x1031d4b73ca96348810c01),
(0xba7689543210,0x105a8e66b1047b92518801),
(0xab7689543210,0x1052cc76350473d2510c01),
(0xba6789543210,0x103996a6b0887b8a918801),
(0xab6789543210,0x1031d4b6348873ca910c01)
],
[
row0_0,
row1_0,
row2_0,
row3_0,
row4_0,
row5_0,
row6_0,
row7_0,
row8_0,
row9_0,
row10_0,
row11_0,
row12_0,
row13_0,
row14_0,
row15_0,
row16_0,
row17_0,
row18_0,
row19_0,
row20_0,
row21_0,
row22_0,
row23_0,
row24_0,
row25_0,
row26_0,
row27_0,
row28_0,
row29_0,
row30_0,
row31_0,
row32_0,
row33_0,
row34_0,
row35_0,
row36_0,
row37_0,
row38_0,
row39_0,
row40_0,
row41_0,
row42_0,
row43_0,
row44_0,
row45_0,
row46_0,
row47_0,
row48_0,
row49_0,
row50_0,
row51_0,
row52_0,
row53_0,
row54_0,
row55_0,
row56_0,
row57_0,
row58_0,
row59_0,
row60_0,
row61_0,
row62_0,
row63_0,
row64_0,
row65_0,
row66_0,
row67_0,
row68_0,
row69_0,
row70_0,
row71_0,
row72_0,
row73_0,
row74_0,
row75_0,
row76_0,
row77_0,
row78_0,
row79_0,
row80_0,
row81_0,
row82_0,
row83_0,
row84_0,
row85_0,
row86_0,
row87_0,
row88_0,
row89_0,
row90_0,
row91_0,
row92_0,
row93_0,
row94_0,
row95_0,
row96_0,
row97_0,
row98_0,
row99_0,
row100_0,
row101_0,
row102_0,
row103_0,
row104_0,
row105_0,
row106_0,
row107_0,
row108_0,
row109_0,
row110_0,
row111_0
],
pack0, 2561,
#[0x1f753f5e7dbfffc00c743cb7f7fffcab1212d1cf20725eeba7fd77ffdffefffdfe49235004b91073085400a68a00737ebbe09eae105ee70a7615fffeffbebbedfbdfc005010410801140820c1180102a1801002614598288151c510393b010675a2981f90cdd2f58cbccdc4ed280ed3deefe39eff877c2bfeeffe7fdfe9fcddbffffdeffdddcfe00000000040000000000000000000004080000000002001001840000001000123000220082400006480000220200c024044800210004418049014019804241024028381a060191904dc8243b362e30e261a202444020adb640ae8bab23b62fea65ad8b2eb3fdea6eedff92f7fbfec000000000000000000000000000000000010000008200000000020004000080001402430400302164a015c034300040208581b44259c17cf32b996f6deb9baf400000000020000810168ff,0x1ff2effe393f6fc13c26ebffdffff0040648b08225625dd946da6f5d7ffffefdf80010000020489005ca8a01c0001677f095e3a02132e28adab99bfefffffffffbefc40000000041004004404041001000000000000328805018000081c821240c0801700458935894044c0ad394070f927a1c64bc6ec6bacd32fddfee9fedfbfbffebda7ccefe000000000040100000000000000000000000400000000200000000000000000002200800000001000000000102000004000000130a0200000090000020214400500060000c0400015220041940223108002600c5d10090f73a0bfce932a6f74e64eeb74da1decf6ab25bb7ffeffd4000000000000000000000000000000000000000000000000000000000000000000840000200006020200440050000c0400185b9035a4141ad306a6f6ded7abb00000000002000000012dde,0x17f00032012f63c0100000005bbe6000000010000000000002004204289702a1880000000000000004000000000000020001008000020000000080280da41885320c000000000000000000000000000000000000000000000000000080000000000000000040000000000000000000000000000000040000080020000480002001c1a80010020200000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000006000410008000000000002020100000000404000000420040000040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020000000000000000000000000000,0x17f02752193b47c0080831b0977fd005000091010140228a11637367e05a6ce9e80000000000001009081000c0080056b82116c00002c40a03399d64b8bde374ee120000000800000000110000000000100804000000401041000012402000c400484848044901800004500a0101622c01381658102ec2456c2463174c120d18f86596749ffef2000000400000000000400000000000000800000000000400800000000080040000000040000000001000000202100001040000000000400002000000009000000000200800400410c020084a00040000002a4240114000a40101880000822d426026150e035a048464cf09e3581600000000002000000000800000000008000000004000000000008040000000000100020000010000300011800000000000840004000a010882080020690023a040100000002100800000017,0x10800000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0]⟩

private def group0_0 : List RowInfo :=
[
row0_0,
row1_0,
row2_0,
row3_0,
row4_0,
row5_0,
row6_0,
row7_0
]

private def group8_0 : List RowInfo :=
[
row8_0,
row9_0,
row10_0,
row11_0,
row12_0,
row13_0,
row14_0,
row15_0
]

private def group16_0 : List RowInfo :=
[
row16_0,
row17_0,
row18_0,
row19_0,
row20_0,
row21_0,
row22_0,
row23_0
]

private def group24_0 : List RowInfo :=
[
row24_0,
row25_0,
row26_0,
row27_0,
row28_0,
row29_0,
row30_0,
row31_0
]

private def group32_0 : List RowInfo :=
[
row32_0,
row33_0,
row34_0,
row35_0,
row36_0,
row37_0,
row38_0,
row39_0
]

private def group40_0 : List RowInfo :=
[
row40_0,
row41_0,
row42_0,
row43_0,
row44_0,
row45_0,
row46_0,
row47_0
]

private def group48_0 : List RowInfo :=
[
row48_0,
row49_0,
row50_0,
row51_0,
row52_0,
row53_0,
row54_0,
row55_0
]

private def group56_0 : List RowInfo :=
[
row56_0,
row57_0,
row58_0,
row59_0,
row60_0,
row61_0,
row62_0,
row63_0
]

private def group64_0 : List RowInfo :=
[
row64_0,
row65_0,
row66_0,
row67_0,
row68_0,
row69_0,
row70_0,
row71_0
]

private def group72_0 : List RowInfo :=
[
row72_0,
row73_0,
row74_0,
row75_0,
row76_0,
row77_0,
row78_0,
row79_0
]

private def group80_0 : List RowInfo :=
[
row80_0,
row81_0,
row82_0,
row83_0,
row84_0,
row85_0,
row86_0,
row87_0
]

private def group88_0 : List RowInfo :=
[
row88_0,
row89_0,
row90_0,
row91_0,
row92_0,
row93_0,
row94_0,
row95_0
]

private def group96_0 : List RowInfo :=
[
row96_0,
row97_0,
row98_0,
row99_0,
row100_0,
row101_0,
row102_0,
row103_0
]

private def group104_0 : List RowInfo :=
[
row104_0,
row105_0,
row106_0,
row107_0,
row108_0,
row109_0,
row110_0,
row111_0
]

private def pack1 : Packs :=
(.branch 432
(.branch 208
(.branch 96
(.branch 48
(.branch 16
(.leaf 116 0xd400000321dd96345464150000000d4000002f46670bb9c214c0000000d40000023e3aab579c44a50000000d400000299e6a856f408c30000000d400000263738ec0b868c30000000d40000031f63ce888468c30000000d40000031b2b1dd88468c30000000d4000002e333a1d8a068a30000000d4000002f3a3b3869c08c30000000d40000027c7594b4fa20430000000d40000034aa3cc541a848b0000000d4000003e8abd6041ae4a30000000d4000002c797be345a840b0000000d40000013d747e051a04a30000000d40000025e2b8c4498c48b0000000d4000002e0a3afc47264230000000)
(.branch 16
(.leaf 116 0xd40000029cf4b0569888c30000000d400000274c6e7d19885430000000d4000003cd4381d4e2e48d0000000d4000002c4cdde339981580000000d4000002f3a3afd88468e10000000d400000299e6ab56fc08c90000000d400000254ee047b9885430000000d4000001c1d596347264250000000d400000270b3aec59064870000000d400000233c582c698c88d0000000d40000031bebd056a608c30000000d40000038b15fac663440d0000000d40000015e34b2a6e044a90000000d4000002e33b0f58a068c50000000d4000002f33ba9d98468e10000000b8000001f58d72b361e1490000000)
(.leaf 119 0xd40000005054773826ad1160000001a8000000688f36ad45582640000003500000013a0f52237ac2b080000005180000039c146ee51ae08b0000000d4000000622079512f8d12a0000001a90000408e9b0036605a45400010030a000000e61d341cb0225600000006a00000026abb0ec5d564a50000000d40000005e42714ce35410e0000001a8000000467d2889e75022c0000002e0000000f05a5f0289e26180000006a00000011f9ca2272b408b0000000d400000035e6ac29ac689860000001a80000009704eb1127a121c0000003500000008fba30d4d1a04580000000d4000003e344f356a308c90000000)))
(.branch 16
(.leaf 119 0xd400000070d0725cab5898a000000170000000b820e46138a921c0000003500000012a7c6f6039c2a480000006a4100002b89ca3d7e0c88b1000000d400000054277588b2ac90e0000001a9000040bcbd2a15e8c2264000200350000000e91e695aeb305480000006a4100002e13b27788c68162000000d400000076758e6aab501340000001a80000007d0d658c1b195240000002e00000010e5a8e23af444580000006a00000028fa3a9c132648b0000000b800000053828e35fc681160000001a8000000bc6eec193ca122c0000003520800008595a32b79420584000006a4000102b07ca8d79988250000400)
(.branch 16
(.leaf 119 0xd40000003be54108f46890e000000185000000d288ff753e8121c0000002e200200132eee667bd90a480800006a40001027af500b99829290000800b80000003e179746a54c98a0000001a90010005f47ad1198c150c004000352080000a6b1ff441bb28384000006a4000103072bc99a7e880b0000400d400000053d7618d34ad10e000000170000000cbb1288d455930c0000003500000014881df8352e44980000006a40040030e7caae719c80d0020000d40000005e635d6af46811a000000170000000d0beaab9d8d0254000000350000000ead079583a328680000005c00000027cb382c4faa4c30000000)
(.leaf 119 0xd48200004743b150f89911a2000001aa000001bf466a31b888118000002350000001af1548837e224380000006a0000002fd130344a564870000000d4000000581e550cfc689860000001a8000000d07ae3815e9921c000000350000000c29a8a1e3332a480000006a00000020ac289e1ac44870000000d400000051e27538344c9160000001a9000040ae172a35f87202c00010028c0000011e1945eba2225480000005c0000003a183b284d684930000000d4000000313ca308ae4c90e000000170000000c7bf0095aae23140000003500000014f1de8e853346480000005c0000001e35462b53ac08b0000000))))
(.branch 48
(.branch 16
(.leaf 119 0xd40000003a655846b28c1520000001a9001000d6072aa1f8c228c02000028c000001327e839d0fc2a880000006a4000102545e8ccbab214c0000800d5000000be741d6a288d198000000385000000eccbba1587323240000002e0000001ccd15aa377204c80000006a80000065e5caa979320430000004d40000004e9fc03b8d70a920000001a90400005bd8f4743c2141c200000352080001435a59da2d420584000006a0000003522ad177e340990000000b80000004e32728896ac9460000001a8000000dc551b1946a922c000000352000081a55580ecf03451800080061400000262ea9d561c40870000000)
(.branch 16
(.leaf 119 0xb80000004098d7d60bb0a86000000170000000e73d2895aae230c000000352002000ef5e6943c1c44580100006a00000027a338ec4bd64950000000d48008003dcd9ac2210d2860040001a80000005ecac66238b121c00000028c0000011fc14a830e22548000000614000001f1a2753930448d0000000c28000003c3a96c6960c91a0000001a90010009ebba615a7023840400003500000014f518784de344580000006a00000038b330ec4a5648d0000000d4000000409dc38b0b98a920000001a900100097072b061c1a42c008000350000000ee42511a8b324380000006a0000002723bcec59560950000000)
(.leaf 119 0xa30000007660dd6ac3951920000001a90010005acac316181950c00400035000000131bde762eab05480000006a00000020ef20ac77b448d0000000d480080027a3a288ce10a860020001a8000000bd0971ee3d015280000003540000032e4cd662f990218000000dc0000003e1739284e2c48b0000000d400000053e35446b28c1160000001a800000042eb070e4c9922c0000003500000014f9d55a3d1a04580000006a41000023a3d8a87c4c88d1000000d4000000409ea2898bd0a920000001a8000000a3e68295ccd12340000003520800010bcaca5aed102184000006a8000005d32e683ba708c90000001)))
(.branch 32
(.branch 16
(.leaf 119 0xd5000000ba65c389540d1860000009a9001000ae0f3795a78228c020000350000000cc1a7f1abd304680000006140000030b3dcec45384190000000d40000005d3894469f5890e000000170000000e63138d5a8ea31400000035200008132eec3437a028380001006a0000003d0846f059a84870000000d40000003b3d804697cc90e0000001a8000000ab40e8d1356121c0000003500000012e55c0e2f932438000000518000003e703d6041a84a90000000b800000045d8d02af56898600000017000000087d6a2d1eed029400000028c000000f235ce2612b2a280000006a40001025ef9a43988690d0000400)
(.leaf 119 0xb80000005c3e5620df88926000000170000000e1eac41556a122c00000035208000159de052bec4454a0000006a0000001321cf727a5408d0000000d400000033e7c1512e8d11a0000001a8000000e44afd632d1a32400000035000000133e1c1a2ad624380000006a4004003d39caa073308a90080000d400000046305158fba894a0000001a8000000a83d2e0d455922c0000003500000018d89f732f5304380000006a40001025ecca58981690d0000400d480002033bcae07568118a000080170000000982ee3b17c993140000002e000000130bdc622eab24680000006140000039b35e2c68388c90000000))
(.branch 16
(.leaf 119 0xb80000004418bbd10e74a86000000185000000d1f0f58106a1264000000350000000b995a1acad606480000006a0000002fd03a344a564870000000d40000005227750d34ed1620000001a80000008c71a5716a9923400000035200008084d2b21d7a028380001006a410000250ab85c5ba64230800000b80000004c4673b1558d1860000001700000005e3128a9e8d130c00000035000000128795423d5a24980000006a4000102545ceee38b81490000800d400000030bc78ea288ca980000001850000008fe6a5418d11264000000350000001487a5503ef446880000006a000000285e5643cf4054c0000000)
(.leaf 119 0xd40000005217960cf3b11460000001a80000005c3d2c09e75124c00000028c000000d43f5166f032a480000006a000000251838ec5daa48d0000000d4000000352c1bd60e8ca920000001a9001000a608ea74611a24c0080003500000014841f7acf3344680000006a0000003e132eac763448d0000000d40000005e3776609c5c9160000001a9000040aa3f7785e708560000800354000002e1b33558f844648000000ea000000287f3b0659a848b0000000d400000045dfd428ee68986000000170000000983caa15d71128c0000003520000817c6353180e148d00004005c000000220efdc585ca5430000000)))))
(.branch 112
(.branch 48
(.branch 16
(.leaf 122 0xd4104000047cacb3367604640800003504000103d41c3297a3a1250000080a3100100054bf34b9866043400400035040040013e7416079d850d0004000d410010005cd8f8334d5844c00100030a41000011a1d9e66cce10b0400000d410010007f58b851cad02640400002e04100001335e80f7f4a11302000001a8000000eb40e8d1559921c00000006a800000599ecc857a308c30000001185000000b0aee8d6781a314000000051800000264f8a35643854900000001a80000009d0fa3b01d5952400000005c8000005d3a313ea8468c500000021a8000000bc3cac41e8d124c00000006a80000065c74a998fa20430000008)
(.branch 16
(.leaf 122 0xa3100004054eae47f333843400004035040040014a23c5e9bd61230004000b810000404cc3f0a5e72841c00002035040001010f0566319ca5070000080d410010009d1166e1d73141c0010003524104003095cfce6abc80e1040000b81001000579ee4676b184340010002e04100001675cc253cb810b0800000d410400005c8765d1c2f05241000002e041000014e738ef3a5610b0200000a31001000bd099c0e962146400400035040040010e6cd3316665490004000d4104000047ef6531c7f04640800003504000103cd5381e4e2a0870000400d4104000043911bd658c143810000035040040014f630709bd65070004000)
(.leaf 122 0xd410000408d1f461df72941c00002035040001016b2b219ef5810b0000080c29040000b308ea767c1a26440000028c40040010fa30f584465430008000d42000001660d7a8c7b1a32400000075040040015044fe6718a50e0008000d41000040cbd8f0b135602640008003504004001394c46fda2a1b10004000b810000405c3161a1e72950c00002035040001015e5cc216ee81290000080c29040000ed5736a589c84542000002e04000101582b25cfe6610b0000080a310000405ceae43588784340000802e040040017d632f992e61130004000d41040000c2cf471135a321c40000028c40001010d7391d46264290000100)))
(.branch 32
(.branch 16
(.leaf 122 0xd410400005798c6a1c7a94340800003524100103513baa986668130800400d410000405198e8f8e76042c00002030a41000010ec4b3566305430400000d49001040afcfa962605a42c0084002e040001014c6b821ff5610b0000080d41000040ae272ee9f95021c00010035240041016a25ec8844cd0b0010400d41001000988ca2b1bf5023401000030a40001023e0c65dd41894c0000400d410010004fcd4d3e6b184640010003504004001d8b4e235d6608d0100000d4100100043bd0195d7a1434001000352410010370ecc6569e88131000800b81001000d15ec866795848c00100035281000059f6268b99420430800008)
(.leaf 122 0xd490400408efd4066621a48c2001002e08000005ac255131ee84c30000001d41001000706161e129a968c00100030a41000015e23bac71e05070400000b810010004fe704a199a941c0040003504000102f332ad699c408b0000800d4104000074f8a84e6b1021d00000035241001028f9ca7b8a6680b1000080b8100100041d0f4f477a142c001000350410000204f4fdd1ab85198000000d410010007608aaf86b1162c0010003504100003e35c1306ab888b4000000a310010004e8d3c0b18116a400400030a40001015c43f2e6f405070000100b810000405310e39c7d5942c0000203504100001338cf617dd81290200000))
(.branch 16
(.leaf 122 0xd49040040d38bdb06962243440040035040040010bdd8446e7c5430004000d41040000546b196278e944c0800002e0410000295e3c1d98c61070800000b810000405f3b0181dce144c0000203504004001f46b9bc160651c0004000d4100100043d0e4dc6b1941c00100028c4004001782bd9ca6065430008000d410010005f0d6181bf2944c00100035041000011eecd35623214a0400000b8100100077c0b29c6b1162c00100035240041015f84ac88660d430010800b8104000047cced3e6b1844c0800003504100002833a0868f44c874000000d410400005c513999e76141c080000350400400210c58b077bc8870080000)
(.leaf 122 0xb8200000179052c09f8f130c00000075041000015eec07073ba50b0200000a3104000077852e8110a16a410000028c40040033f7cd0569888a90020000d41040000684159c268e944c0800003504000102c4fdda1633211a0001000d41001000543d2981eae144c00100035041000022078984af52d154000000d410000404feb0d3dc770464000020350410000150fea447eb85430200000d41040000b0eea299f7502348000003524004102bc26bc1908690b0020200d4100100043bf29dc6ae142c00100035041000014e0fa739a561070200000b81040000762131a8799162c0800002e040040017a4682c6e5c5070004000))))
(.branch 48
(.branch 16
(.leaf 122 0xd41001000a1197cdc3f0b42c0100003524104003e163c8d87468131040000d41000040548f2e3dfae041c000020350400010260859f06fca8870000400a320000016b8d56f2c41930c000000b5040040010e44da572b052a0008000b810400005a3d41a1d73142c08000035240041030aecc656bb880b0020080d41000040ad4179dc6f1942c000020350410000103e50c292e4c874000000d49001040a398f466ad1a02c00802035280001061cfebe8884688b0000404d4100100077e501812ba162c00100030a41000010cc596765c05130400000d41000040a9f8c4c2e7614340008002e040001015674118bab85070000080)
(.branch 16
(.leaf 122 0xd41040000951f07c0bba342c80000035041000017044d60733a5450200000d410000405c31a9c1d73150c000020350400400253de0846ef888d0080000b81000040d11ef0a6795841c00002030a4100002677bc84bd888a91000000d4a00004187e72bf42c2230c00010128c8000005c235f838a068c90000002d49040040cefb3435a66202c2001003504000101072be6619d850b0000080c290400005c40ee76181944c1000002e040001016e1cc45733a5430000080b810400005bbd00f5caf142c0800003504000102f21ca866f588870001000d41001000766b08e529f06a40010002e040040013106be065cc5430010000)
(.leaf 122 0xd410400005e3f4681972942c1000003504004001307d98475fc5070004000d410400006acac099fd6142e0000003504000102f5306e51bb85190000080d410000408bbbf11ad62156000002035241001034a2bfc16f8890e1001000d41040000583f6409d8d128e0000002e0410000160fcdc5733a5230200000d4104000042cac119f76150c080000350400400373540e04bd8c8b0040000d410010005ce76531caf04a400100035040040015f3b0f09ac65070004000d410400005431ee81973141c10000035041000014e3b35e9a161250400000a3104000046e94fca031069410000035041000016a332e993d610d0200000)))
(.branch 32
(.branch 16
(.leaf 122 0xd4904100082bf61b1a67203442000035041000011f9ca0f77381130200000d410010007cd518992ae022c01000035040001017103da897465150000080d410400005cb336a5dce046408000035040040017103da897465150004000d410010005318f8c65f9841c00100028c41000026e5dcc180ba9491000000b81000040571d38a5bfa042c00002035280001059b03ca87f408c30000401c2904000043e12cd5b9c144c10000035040001017063da897465150000080d490010405b8d6112c23342c0041002e040001010ef404572bc50b0000080d410400005c18f47ad1195181000002e040001013c34a457de85430000080)
(.leaf 122 0xd410400008131b9ac77615240800002e040001014f9d23977381230000080d410400005871619dd73141c080000350400400151bca706ef85130004000d41001000813f8712e761434040000350400400170f4a6079d85130004000d4104000054312ee198f141c100000350400010264fd0707dca5070000080b8100004050f7753deee048c0000202e040001010ef51447ab850b0000080d4100100043cd41b1bfa15240010002e041000010cc6a6c7f385430200000d410400007eca8181656164c08000035040040016e3ca606f585070004000d41000040cd4b8181f76142c0000202e04000101620cb616f581230000080))
(.branch 16
(.leaf 122 0xd41001000778531996aa06a400100030a4000102be0ea5cd0169490000400b81000040583f3115cce948c000020350410000274fe06877385510200000d410400005c4ceb1a195950c1000002e04100002b434fe171d21070800000b81040000772f01a17ca162c0800003504004002759997cc2b211c0080000c29000040bf30688fc21a46400010035041000017d3526c77b81190200000b810000405a0d0de5f8e848c0000202e040040014a232cf9ee61130004000d41001000811f8612ba634340200002e241001028cb46e1a7b880d1000200d4a0400016a9b3e8543581184000007524104002e53dcc4a708d0b0820000)
(.leaf 122 0xd410000404f8f3615c7a94940000203504004001513ba469ac65230004000d41040000543f2919fae150c08000035040001013e27d4479d85250000080c290400008e8ba2f5f1322a44000002e040001013044de871ea5070000080d4104000057cac1c26f1941c08000028c40040017cee82565c05610008000d410400005440ebc21b1950c100000350400400159ac27e7e3a10b0004000d49041000dd5f342291a342c2080003504100002546c1b82f1ad134000000b810000408d1f87a1e72941c000020350410000108fcbc6763c5070200000d410000405ce2f8a65f1849400002035041000015103a709ac65070200000))))))
(.branch 208
(.branch 96
(.branch 48
(.branch 16
(.leaf 122 0xd4a0010017542a953e85810c00800075041000022ef71ac758851a8000000d41000040991f4711bbe141c0000202e04000101381cc457e6a5430000080d410010004f9940b1d7a15240010003504004001e084d605ea85a90004000d410010007d4d41b358195280010003524004102be65c0f930690b0020080d41040000bd423bd019ab42c8000002e040040019994a0d562c1a30004000d4104000054772c19b9f141c100000350410000204fe1ec643854a0400000d4100100081312fcc6f5942c04000035040001010cec1c677385070000080d4104000042bb0419976150c10000028c41000017a6319d92865070400000)
(.branch 16
(.leaf 122 0xb81000040583d3f15caf142c0000203504000103551f06c6f8851a0000080b81000040f91d38a5d8f042c0000202e08000005f226a847ab88e10000001d4104000042513fcc195941c1000003504004003e56305893565070004000d4100100088312fc1eae142c04000035041000019f0aca53ac41a90200000d410010007a5f088575706a40010002e040040016b332cf9ec61130004000d410400004c712999e76141c08000028c40040014c730ee82565510008000b81000040537d49bddee042c0000202e040040010b9c0438e5c5070004000a320000017f28e8d64099314000000b5040001017b9c1286f5850d0000080)
(.leaf 122 0xd41001000547d2919bbe142c0010003524104001df0b1bca4669152020000d4100004055c2e898e7e042c00002035040040016e3d84475fc5070004000d410000408d6b08677d604640000202e040040014ba32399ee61070004000b8104000043bd01f5eae150c0800003504100001fb8c12b260690e2000000d410400004c672981fd6142c08000035041000014a5e1ab9e5650d0200000d41001000b9312981fce141c0010002e0400010170ecc457a3a5430000080d410000408bb1e8b9d6215600000203524104001cba502f888c9a30840000d41000040d53b0119f8e941c0000202e04000101381cdc57a7a5070000080)))
(.branch 16
(.leaf 125 0xa3120820008f7a5d5c0e90a282080005c0a0400018b074ba65d184340800022e048208002cc39cfb2c782161008001a8241001011c0bb7c7de81310200100d4120820009d1a7f338e908702080006a09040040d78aa459bf1021c4004002e048200202ddd9842ee70216200010170240041017223acd9ac614300048001702080000a6335f4bafc08981000000d41040000778b31996ea06a408000006a0820000218c620aebd0a4a040000028c41000014e5e1ab9606507040000018520800017e1ac70d84348c88000000d4100100043bd2919d7e150c00100006a0820000409fa087358ca52040000035040001033528e5e17c650b0000080)
(.branch 16
(.leaf 125 0xd412002080af9990ccd6308c80800406a09041000a8eee77145582388200003504820800429eb078f3f4226041000170241040015f330e899ca5070804000b816002101f266510bbbc09180020406a09001040a390e3c4695a41c00802028c48200202383d2ced9942260800801a8241001035613b3e5da80871001000b816080100a607c3abf3509281000406a0b0400805440eb83fba142c08002028c48208003dc172898d0d2382080001a828108002338aa11ff5818b0204000d412080080a331f1bcef508582000406a09041000c53b0899f76041c0820002e048208002383f21ade9424a04400014624100101fc34b08643894a0800400)
(.leaf 125 0xd412002080852239d87ac28380020806a0a042000668b0e3d7d6062c08100028c482002046858e8d0b14a3208004014624104001f2359a070b09610440000d412002080af958cc47a528380020805c0a042000ce153d3979706340810002e05000020c74f98547ea830e0000109a8280001063f5183e3ac41870000082c2920800817881dcec30348382004006a4a04100183172ba62f9a02c401000b50482080021e075e833b0a16080800170240041010f1d1846ee85490006000b812080080990e6bcbf3508381001006a0900104043e8c511bd614340010802e0582004023847dd87eb0216040010146280040062674bab81d21430008008))))
(.branch 48
(.branch 16
(.leaf 125 0xd41208200085328e3476668388020005c09001040d15ef066795848c0010802e058200402c617442feb02460400101a8241040011e0bd2f6f581190404000b812002080be31d14c9ab0a280022006a0900104057970681cce941c0020202e048008205c8c7819deb02160008801a824104001521e90f6f4a10d2004000d414080002d43a51cef2a0e181000015c0b001080583b3181fd6150c00102035688e00004f5d5138722c086700000146241001026afc03164389310800400d4120820011ddd40a3eea04690800006a0900104054112cc1fae150c0020202e048200204bc330e6358d21a04008017024100101721cb4e72be1190200800)
(.branch 16
(.leaf 125 0xd412002080c7a1c330d6348580028006a0900104042c18ebe394343801004030a48208003f847e6348ad23821000017024100103752bce1f5e810b0200400d412082001568e910bf9c08cc00200051890400409f07bb329a2246440020035048200202a5e9442f5702260402001a8280001063e6f19897465070000088d414002002fcb1619ad6304c8080000d189001040bb873405b82a4680041003525020020c19f3697168d01a20001054624004101fc23b0174889190010400d41208200085378e3472e68388020006a09041000a72ee0994c9821c4200002e048008202f819cd11cd5a8a0008801a82400410172f580c7a3a10b0004800)
(.leaf 125 0xd4120800809c0eea7bd6708c81010006a8b1c000066eb1cec7c2230e48000035048200202148723c358ca0e0800101a82c004201073b0459f4a5450004080d4120020808581f2e07ac28680021006a09041000ab3e24747d194640840003505000020c7baac7cabf010e0000803a828004005f46519093ea5870008001d492082080ef81d14cd0348588400406a0a0000417d454887eaa062c000020b5050210003438b340a6f4b260408001a824004101738cf6672bc1290004100d4140000831d161ccffac083800004451890410005acec3d6181941c10400035048008202e18b260f394a0e0010101a82810800107858621f4a58b0204000)))
(.branch 32
(.branch 16
(.leaf 125 0xd412082000a881dec4d6328982020005c090400404e5338a5f9704340801002e04820020267796c2fbb0246040040170241001017ccca6e77381150200400d414080003511f47a2d2b0469000000ea0900104042915e703ba141c0010402e05000800b43c1487358ca8a0008011a8241040032960cfd1ec65190208000d414084000c2a142b0fa52c581020005189040040c7d8f419b222464100100350482080021f58e3c2e70a16041000170240041022ece86f79ca1130004400d414000082e2b073d0fac2c58000040ea090410007ec5b8b168982350400003505000800b88558cc3ab0b86000800546240041017cc4a2b86065490008200)
(.leaf 125 0xd414002002d6b02898fac2438080000ea0b0010804e8d6681fb3144c0010202e048008202e44769d358c22a0009001a8280001058b05e661ac45870000082d414000082cf5a1a7c1720e900000416a0a042000687d29816f6164c081000350482002021288dee3474a2604002014624004101fd4390ea6069190010400a312002080b78ee15c2232a480041006a0904100043cec676511949810400028c5000800b5f4606b088caa20020011a8240041028ece919b8469380004400d41408400083222b10fac2c681020006a0900104042c18fd63b0343802004028c482002047f3a018c8f12a24000801a828108001a1958465ecc5a30204000))
(.branch 16
(.leaf 125 0xd4120800817e1192c49ab48390000406a09001040f957383dcce841c00110035048008206a8d9c42dfd020e000880170241001016ef4a6777b81130200800d4120020815a1e5333cec08380028006149040040b178ce760c5841c10040035050210003c0c5e88beb0b1a0408001a82410010152ece22733408b2001000d412080081ba767b0b9de08c81002005c09041000811137a43d6342c0880002e048008202ba3c088ddf0a0e0008401a8241001018dc386614c69072000400a314002002d717ec222842e480040026a090410008ceea2b1f7502348200002e05020000c5c3e5d3ae7021a0400011a8241001015e23b1e1ac65070400080)
(.leaf 125 0xa3160021017731e8c560c48c80102005c090400405bbd09bddee04640802003505000020b5651ce834a8b0e0000105a8280040059de0abb13568870020001c292082000af959cfc10b08982400006a09001040dc513981bf6241c00110028c58008403dcd9a076911232004080170240041020d5ce6b1f5690b0004400d4920820815f8f522cd0348588200406a090410006158fcf86b1942c0820003505000020b546b0cc3d88b860000105a828108001a1858705ecc5930204000d4140000831d5443e0faa2c380000416a0b0400805acac181fd6141c0800202e058200402d4c6250feb0a0e0400101a82410400254689f40cead072020000)))))
(.branch 112
(.branch 48
(.branch 16
(.leaf 125 0xd4120020813e0ec2237f548380028006a09040040563fa99de73842c08020035050210003572804abdd0b1a040800170240041017cc582c73ba5610006000d4120800809c1f533bae708581008006a0b0400805410e4e1fd2941c080020350502100034719ec2beb03320408001a82c00420354fc0607ee85070004080d412082000a5378f8472e68388020006a0904100042e11bd618c143810400030a48200202d2c65df818c20e0801001a828004005f2338ac1a5688d0040001c2940020030aeecc6519908680080086a090400404e9d3ea5f76043408040028c48200204f98d418cb1123420010017024004103541ca6773bc1230004200)
(.branch 16
(.leaf 128 0xd49281041060fac4b9ad68c0b0820090d41241041015333a1f9ac61134004100d43447000018962e7e1ac458b1600000d43447000027a42c356fe46610e00000b8344700002be741385a2a5871a00000d4124104101776320e99ca10b2100080a3344700001aa2cd0645085991c00000d41241041011f33b5f82661520410080d41241041013234fa571ea10e0410080d4264700003c42b267d9d81134600000d4124104102c4fe8333a5610b2080080d4344700001197e38bbea62310e00000b81441081019d5680d5f4a1a30204400d43447000018982e756ab060e0e00000d43447000013e7782cd6045d81a00000d4128004105af17a263ac418b0040082)
(.leaf 128 0xd4128004106347aa143f581870005001b8144108101ac5780d5f4a1c50204800d4344700001c42ae78dd566430e00000d4128004106b30fa169f4418b0004104c2924104102cc21ac59f069191004100d41241041017b33ee63ac610b0241000d4128100106338f9d4a2e418e0400084b8128100106c6178b1fe5c18d0200401d51647040028ebcaca9a14c0d5210000a3124104101dc3cb3064389291010100d4144108101f34a83453ea1e10204100d4128004106b107b989f465070004108d4128100105f2298a5d7441990200104c2b447000010a459ac71e0507a400000d4128004106b467a0e9f461070020090d412c104201621cf3bbf5810d0280080)))
(.branch 32
(.branch 16
(.leaf 128 0xb8144108103322cf795e5c18b0204200d4b447040030eab967d39680d1610000d41687000030aab1c453d64878600000a31281040061f9d97462b210d0410008d4168100205c37140bfeac2490200082d434470000215aa34f7d3c2190e00000d5a247001015ec4b287a305435802000d4128004105ab0e42c395818d0100082d4128100105af7438d82f419a8000082d4128104005d20a9ac53ea18e2008001d41241041011e23d9d94c61260410400d422c70000372e2f2e77c408d6200000d41241041013df583c71fa1138004100d4128104005f40cf153aa818d2004004b8144108101ac2e9615f4a1930204400d4128004105faa1e343aa818d0100082)
(.leaf 128 0xa3128004106fc9e823b3868990020801c2b28700002b9d43bd421c1871600000d43447000023f7222969dc2190e00000a3124104102fc23b0665889191010100d4168700002a613b8451dc4878600000d41441081019f9436753ea1b10204100d4168100205a853c297f542190200082d4168004206951ea233f5810b0004090d4344700002b102a709bc45871600000d4344700001847a1c6b9566250e00000d41280041059d38a8c1f589870004401d4128004106b860bba1f4458b0004104d4144108102b28ca265bd81a30204100b8344700003b23590f562c18b1a00000d4128004105abd580fdac41930100082d434470000251baa466abc6230e00000))
(.branch 16
(.leaf 128 0xd43447000015cec07071ea5073200000d41241041011b3bddd82c61460410400d4144108101f854d7e5a5e1a90204100d4128004105af38d571ac45990004104d41280041063f7c2375aa818b0004104c29241041029ef5903ba069191080080d41241041017223ecd99ca10d2004200d4128004106b519a0e9f461070020090d412410410222338fddac61194004100d49281041060cf7a8c65e880b0820801d4344700002338af717dd42190e00000d43447000030762e7e1ec458b2600000c29241041035f01ae883c69191080080d412410410355dc2276ee81074004100d41241041029c0bb066f889381004100d4128100106b30fcb4fa541990200104)
(.leaf 131 0xd4125020820d29fb23fbe8c2320420821a86891c10007d18a833656064c5900000518920820815e1378c5e2348c88200400d43447000025182a706abc6130e000001a82482082023ec7b3f25cc2640820100350d11c0000817ca919d4f190c38000005c1a238000198226b02f542c38d000000d4124104102a20cb3e6e7c13104048001a825000820d701f54dfe8830e0008208350d11c00004e0f8f66dc989843800000518920820814667c8f5e2348c88200400d4128004106b339a329a5418b00041041a8688e000041ee408addc8c921c000002e0d11c0000d070e9613ab190c68000006a094002082c4226b90f2a2e480020820d4128104005a223d31bac61150210008))))
(.branch 48
(.branch 16
(.leaf 131 0xb83448e08002de7741f2e8c226c600001466891c0040cbba7519c60c464d00400350996380100ab05c337fa508593000406a1a2c7002016a6c1387f585073200080d422c8e00204acb13e635852174400201a86891c00407e5231ac2d5a864380100350d16380100b576110bfac083a9000406a09281041063a6c416ff5818b0209001d43448e00203c10f4e127b930e4c02001a86891c10009f02bde5bd508643880003508b23800815305c8fefa1083b1000806a1a28700005f82ac46b5066580e00008b82658e004028cc7853feb02162c00101704ca1c20008cd2b8a77d58834581000350d12382000af33d1a385e083b8040006a09281041063bdd4329ac60872022001)
(.branch 16
(.leaf 131 0xb83450e0000bd0578a17ea8c863400021a824a0410418e8bd2337d6061c090100750d16380100e0a173c6faa3038b000406a1a287080018542e731bd660b0e04000b83448e08002dcfb252eb9821a6500001706891c00405e6728a5b97050cc808003504940820835a8550a7fac0c58104200ea1a28708003b234f615af818d6204000b83448e002065dd84ceebd02266402001706891c0040ccdf3085756062c680400350494082083599cb1a7cec08581048086a1a2470010133bd80cfe2a18b1600800b83448e080035ceb04eaa9831634800017024a0410417953388b7d60634088800750494082082fd11a5f4d630439010800ea1a247040018a6a1c1d3551872680000)
(.leaf 131 0xd43448e00202f04a772de94216c404001a824a041041b13e68ce695841c0821042e0494082083aa8fe7ccf6308581101086a1a28708002873a0469f4a5875204000b83448e002041a884de16b131634020017024a041041b18eb287fd6062c0880806e0d1238200086237f509aa8c58d400005c09281041059d7c422ff5818b0221001b8125020820d8d4f815feb03160440403a868a1c20008110bbd47b998343810003504940820833d7ea0d4d630439010800dc1a247001033e2c26557a818b1a01000b83448e08002fa7a418ee7021aa600001a86891c004058117ce1bc6c41dc00040350d14384000f2b103c4fa52c593020006a1a2c7002010d03a5c1f585079200080)))
(.branch 32
(.branch 16
(.leaf 134 0xd434511c20404c8364f97d2862d8810403508b24704102bf9ca276758113c208800d416891c10406a6558dd5ec884d1842002e0d168700205e86ae0f7d5c20b3200082d434511c2040868cbab0ef60637081080350d168700205995763e3f2a2073200082d434511c20409d1ca835def0984381200350d144708102742ae7577bc2190e04400b834521c2001dcab3087dfa062e481000b505a287001058f438a61ac688b8600404d426511c2040b18cf9f577a883518108035099447081022d4be6f5f562194604400d434521c200187a360dcef2864f081000b508b24704102b41cfe6731a1075208200d434491c10408d5338fa7d5841dc01040350d144708101177c2379e6a18b6204100)
(.leaf 137 0xb83462238e000f1be607af540c98de00006a1a3111c70004e8351f37ba061dc07000350d1888e38002808bd91afc9c0e1dc0001a868c2871c001f042f8897cd58716c4000d434494382082d4d7aa5efab10c8710400dc1a24a1c1041795f3088fd6062c6a08007508b888e380039ef382af5444338470001a8689287041063a6f43c3f581871641001b83462238e000f9c6512a5740e18de00005c1a3111c70007ceb383558b062c6f000006a0b450e0800bf064d1bf56441a4c20010350d144708102740aa6e77bc2310e048001a82d12382080d4eb3d4a05d11343082000d4344a1c00418ea23e647d5a81c38010045c1a288e10203c445e1fbeb031a64084003508b28700106065ebbb1f52a0ba200104))
(.branch 16
(.leaf 146 0xd434622631c71c059f32867cf50c2c3b886006a0b5112c71c10958fea32faf220b26710011a82d444b1c70424e0bd9eb7c6881c59c40046a1a3112871c105cb8d431fee620b0ee200102e0d14611c7040788b342bfd5062c6b108000d434622871c0069c8fa26fd58187b01c0080350d188a1c7001a31157c43fab81c3d800040b834518871c005e94fc2c3f5418b1b440020350d14611c70407a5888f37d5061c5b104000d434614471c1021ab5e3c5ee818ba21c400006a1a24a1c10418fafa8c5e75082c3884040017068928704105e52fc223f5818b1a80801005c1a3111c70007f0949f15ca068c6f00000017068c4471c001a3bd80f5ecc18b1bc0000005c1a24a1c1041770d3a9cfba062c690400401a868928704105a94f42bdf562190e20801)
(.leaf 149 0x1a845c4632871c706bc7d6375cea207323b801)))))))

private def row0_1 : RowInfo :=
⟨0,0,0,0,0xffffffffffffffffff,⟨0,0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ffccf2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ffffffffffff9a5fbdd9fefe564c803068c5661020843a5600000000000000000000400000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row1_1 : RowInfo :=
⟨1,0xe0,2,0xfffffffff000000000,0xfffffffff,⟨0,0x90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x80000800044400000000001600000000000100000004105400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000001008000000080000024831a05a900000000000000600001000601c080840b899ec8fb000000000000000000000000000002004010011c1000800102208c19aa959ce21dbf000000000000000000000400900000001006080c042b6e00000316⟩⟩

private def row2_1 : RowInfo :=
⟨2,0x700,2,0,0xfffffffff,⟨0,0x2003000000000000000001000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x50040080180011c90000000000040020000041a0600000000000000000000000001000000000004000000000000000000000000000000000000000000181000000000000000008080000000000000000000000000000000000000000000000404090c00000102,0x20000003000000850800000103028002091b4000b1102a548045608d404210000000000020100010000000000050c4000321159809001c5b0692a490c9c811c311000000200000008820008401c4428002e40cd131d452b2c001005bf⟩⟩

private def row3_1 : RowInfo :=
⟨3,0x7e0,3,0,0xffffffffffffffffff,⟨0,0x2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x500400005a0001010000c0000004002002004100400000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x21000803000000010000010103028002810a4060b1902410a0444881400000000001010113a04410020000020044d40003355141010010b91282e01089c8018311064822008820c098600c80140600c02000604a00420a8018c661f80⟩⟩

private def row4_1 : RowInfo :=
⟨4,0x120,0x1000,0xfffffff3cfffffff3c,0xc30000000c3,⟨0,0,0x148400400000001010240000000000000000080048000000000000880000000000200000404000000000000000000000000000000000000000800401000000000000000080801000400042020000000000000000000080000000000000000000000000000000000,0x20001040852d0020081a2083080040004001046802004da0002008018515004080042004000000082080500820104104080000800090080000000002020e0020004000201004820040000000008004000000000000000000000000000000000002000100000000000000⟩⟩

private def row5_1 : RowInfo :=
⟨8,0x220,0x1000,0xfffaebaebffffff28a,0x514000000000861,⟨0,0x80000008000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000000000000000000000000000,0x80402c8000000000080180418000400000000060000001a000000000000000e40004010220000008000044000800400000000000010000000000000000001001000000000010080001001000000000000000000000000000000000400000000000000000000000000000,0x90c02d8210b10201104114cc4800004028403008224491c000c000000000000000040000280c0000106000092a00000000000012002008060200010002000000000020000040105050040022058200000000010000000000000000000020000002000002000000000000⟩⟩

private def row6_1 : RowInfo :=
⟨16,0x420,0x1000,0x5d75d75d7ffffff000,0xa28000000000000145,⟨0,0x80000000000000000000000000004000000002000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000,0x804038800004000800088041c0000000000000400002010000400000000880000005010440400404000004200000000000100000000000000000000000000000050000000110080800800000040002000000000000000000400000000000000004000000000000000000,0x90c00d80091e00001001bced000002401001009c0200b49400020000000000008000200004008008206051288e000000000040030080040100000000a0088080400400200000104000052002040000000000000000000000000200000020000002000000000000000000⟩⟩

private def row7_1 : RowInfo :=
⟨32,0x820,0x10000,0xfffffffffffffff000,0xfff,⟨0,0x400000000400040000008000000000000000200000000000000000000000040000000040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000,0x8019402004000008010003c8000000000000400082008000001000000000000000010200040404100044000800000000000000000000000000000800400000040010000001000008000400040000000000000000000000000008000000000000000000000000000000,0x10000d429fb9002211c0a20d4100020600c404140000cc7200000001000000008040000000081108006013082600000000000020001000000000802204000480000001001004831000052002040004000000010000000000000200000040800000001102000000000000⟩⟩

private def row8_1 : RowInfo :=
⟨34,0xf20,0x10001,0xfffffffffffffff000,0xfff,⟨0,0x2000000000000000000000000000000000000000100000000000000000400000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000010800000000008412000200428060000000000000000000020000400000010800000001001000000000100000000000000020200000000000000000010004000a0800002000000000100000000000000000000000000000004000b0400000006,0x1000000810000080000400002001100400180280100044881404000000100040053a00500000000404040040003444108a00014491a0260948a880181110802000120902000a801410048400083c48d1811c052b0c24802002⟩⟩

private def row9_1 : RowInfo :=
⟨64,0x140,0x1000,0xf30f30f3cf00fc0ffc,0xc00c0000c0000003,⟨0,0x80000000000400002000008000000000000000000000008000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000010000008000000000000000000000000000000000000000000000000000400000000000000,0xb80000000889000000018004400002000000400008904500000000000000013002001000208a000008409020a000000000040200400000000000000000000000400800000000200801000000002100000000000000000000000000000000000000000000000000000000,0x90800800008000004021010cc00100050640004a0129805a04000006020004031000802018002090440040d31020400000000000000010010008000021804080000001000000001080000020000881000000000000000000000000000020000000000002000000000000⟩⟩

private def row10_1 : RowInfo :=
⟨72,0x360,0x1080,0xfffffbffefffffbffe,0x4001000004001,⟨0,0,0x8000009000000012008400000000000000000000110000000000000000000000000000a00000041000800000000000200000000000000000000000000000000000000100000000000020001080400000a0100080080000100002000000003800000010400000000,0x10800800008000004001010c00000045000001090200808000080000020000000000000800000280460440c008000000000000020000010800000000000000000001000000000000804c417a00089800000000000000000200000000308040102000020320ec00000000⟩⟩

private def row11_1 : RowInfo :=
⟨80,0x560,0x1080,0xff7ff7f7dffffd7ffc,0x8000080000020001,⟨0,0,0x40800000000200940000000008060000800080200000000000000000000100001000020004000004000000000000000000000040000010000000000000000000100020800010010800100000000000000000000000100000000000003000104080800000000,0x1000000000000000000021080000000404001143802180090000000000000000000000201890004042140872060000000000000400000080080000000000000001020700800000040000004006200300000000000000000008000000210000000100008600001000405b⟩⟩

private def row12_1 : RowInfo :=
⟨96,0x960,0x10800,0xfffffffffffffffffc,3,⟨0,0,0x800040100000000000000000000000000000080021200000000000000000000100001000020008050082000000000000000000000000000000800000100000000000000000000000000000308000000000000000000000000000000000000000100090800000101,0x800800000000000000000400000000000000020001001b000000000000000000000000000002404000000012000000000000000000000000000000400000000120000001000808000c8003ac2051000000000000000000000000000000001000048c810148000000c9⟩⟩

private def row13_1 : RowInfo :=
⟨0x80,0x240,0x1000,0x28aacaaca280fc0fca,0x840000021840000021,⟨0,0x4000000c0400010000000800000000000000000000058000000000000000800001300000000000000000080000000000000000000000000000000800000000010000000000000000008010000000000000020000080000000000000000000000000000000000000000,0x100442033b126800008005800202441030410b00a0058890000001022000010404180480088200443440122800100000000000000000090800800840001000010000010000002800080000000028000000000000000000080000000000000000100000000000000000,0x100000042053f0180008ca1008000040410010c804409624c2000008000000009110080010028000244000186240200400120000008000000a00000002200008840000006000e030000042000054001000000000000000000000000000020000000001002000000000000⟩⟩

private def row14_1 : RowInfo :=
⟨0x84,0x360,0x1080,0xffeffaefafffff8fea,0x4001000004001,⟨0,0x80000100000000000a0000000000002000000003000000000000000000000040000000000000000008a800000000000000400000000000000800000000000000000100000000003400002000000000000000000000000000000000000000800104010000000002,0x400040510000000400a000000000200000203083243000000000000000000000008000020104000000826200000000000020000000000000004400002440000010180240020000cc4000008010000000000000000000000000010c0000081001083000800000002,0x40030d0000000000018000000004000800100241010000000004000050001000050040080001800408250000000000000040000000000000020000000280800030120406200422b10d2240450000040000000008080004010800000860100c1100028000002140⟩⟩

private def row15_1 : RowInfo :=
⟨0x90,0x660,0x1080,0x7dfbcfbcfffffc5fca,0x800400000000002001,⟨0,0,0x2000000000000000c4000000000012010000023000000000000000000000008040000002040144080260000000000000000000004000000000102001000000000000000284000210a04804d000000000000000400000000000000084001000d02210024040101,0x1000000002000180000000101208000001708900000200000000010010200180008002620009080c0000000000000000000080000020000000004040001480000a0080001cc44426000000000000004040080104800108000000000852828300c040000060⟩⟩

private def row16_1 : RowInfo :=
⟨0xa0,0xa60,0x10800,0xffffffffffffffffca,33,⟨0,0,0x240000000000094000000000010012000042c40000002000000000000010000000000800a000001a0000000000000000000000000000000100003004440000100000001004040004008000000000000000000000000000000000020000050100cc00400303,0x200000000000010000000000000010000140480000000000000001000000004040800004000f8405000000000000000000000000000000000000820020100200000088023651413770040000000040000020000000008000000000000c1707024201088108⟩⟩

private def row17_1 : RowInfo :=
⟨0x100,0x440,0x1000,0x145145145000fc0fc0,0x480480140000005,⟨0,0x4004000c0400000000100900000000000000020000018000000020000000900000080001020004000084080200000000000000000000000000000000000040010000000000000040040080000000000000000000000000000000000000000001000000000000000000,0x110c1010203bb0142110c0045000210008010500e40608089208004000000000800120025c880084844201c00a80000000000080000000000002000000000000001000200060020a000180104081012000000000000000000000000000000000000100000000000000000,0x80010005390002002015cca02000004080001c0045a826000040100044000051800480200000180008509074000200000000000000024000100800000000080200400210008140c0002000000000000000000000000000001000000020800002001100000000000000⟩⟩

private def row18_1 : RowInfo :=
⟨0x104,0x560,0x1080,0xf75df5d75ffffd0fc4,0x8000080000020001,⟨0,0x40000000000000900040000000000000002000081000000000000000000000080000000004400000002800000000000000000000000000000000000000000000000000000040001400040100000000000000000000000000000000000000100000010000000000,0x100000d00000000010800000000008000000001b88a0000000000000000000000020000040402200289300000004000000000001000022000000008028800020001008000b00080042818088400000000400000080010000000202000100004108100c000000010,0x429000000020000000001000012000000020020000000000000210000040080200100000b4020886100000000000008000100000000141000000002821008802200212040a0100488150800000000400000000080000000000001000206d3000d0200102001⟩⟩

private def row19_1 : RowInfo :=
⟨0x108,0x660,0x1080,0x3cf3cf3cfffffc0fc0,0x800400000000002001,⟨0,0x480000000000000000140000000000000000000008400000000000000000000000000000020080014022200000000000000000000000000000000000000000000000001082040080000040001000000000000000000000000000000000001000100080000000200,0x500042a00000080198100000000008008000205a8f8000000000000000000000000302000c2400014441c0000000000000000100000000000002000000080920000000222a2440c1080280890000000000802000000840000002820802002020302084000004049,0x10000220000102011c0000000000000100002448120008080000000000000040100200140800040401030000000040000080000002000000000000000002002088000002810c840411540856a10000004000010004000002000303040104315e290100800100041⟩⟩

private def row20_1 : RowInfo :=
⟨0x120,0xc60,0x10800,0xffffffffffffffffc0,5,⟨0,0,0x200c00008000000000000000285c000000000000000000000000000000444000108c20000000000000000000000400000000000000000000008000022200d00c0080281a51000000000000000008000001000020000000000101014800400009,0x11100000000000400000000000002000010080000000000000000000000000040004000000010982500000000010000000000000000000200000000000100002100293008a022012210400000000400800000400100000000000050010103010108001003c1⟩⟩

private def row21_1 : RowInfo :=
⟨0x200,0x840,0x10000,0xfffffffff000fc0fc0,0xfc000003f,⟨0,0x8000802000400000000300000000200000000020201018000000000000000000000100001000044008406800400000000000000000000040000000000000000000000800010000001008008000040000000000000000000000000000000000000000000000000000000,0x208308130000259030040a1210402142010040051818000188200000421508080040160589100cc104022080040000000000000200100000004004000100140201000060108a800a000000e3030000000000000000000080000000000000004100000000000000000,0x8000004240041020000000020a9440084420d0880100204000000c602002900802014080001444a5040408800000100000000140004000001000101840040000120800c000140012022044880000000000020000000000000000000800002000000000000000000⟩⟩

private def row22_1 : RowInfo :=
⟨0x202,0xf40,0x10001,0xfffffffff000fc0fc0,0xfc000003f,⟨0,0x10000000004000010000000000000000000000040a0000400000020000480000002400000000002010000020000000000002000000000000000041000020000000000200008880001402080210000000000000000000080001000060001002000000010400000013,0x80000011c80020004001040420000440a000400000280110100004020002000000220800021000000400001000600000000000010120200408000032000000001149044800104000000000004000010000300040080002000000a02c114022000002298,0x8100000000001000000400000000100850000000884042000000001800024049408000000401510501000001100000081200022080094000c001008190200000086400210401c1400040e28c8200800812400102e3f⟩⟩

private def row23_1 : RowInfo :=
⟨0x204,0x960,0x10800,0xfffffffffffffc0ffc,3,⟨0,0x480000000000000000000000000000006000200009500000000000000000000000000400000044000000a800000000000000000000000000000000000000000000000000080001080400041980000000000000000000000000000000000002000002200400000202,0x1240000008120600000000000000010020028400000000000000000100000000008000044040080140000000000000000000000000000000000040000004002000308088004808294885000000000000000000000000000000000000100000120a000000058,0x40000000000000000200000000400021001800000000000002000000001000108000004004000000000020000000000040000000000000002000040000080000824004b20059044890000040000001000000000000200000400000a00000018a000100052⟩⟩

private def row24_1 : RowInfo :=
⟨0x208,0xa60,0x10800,0xfffffffffffffc0fca,33,⟨0,0x100000000000000000000000000000004000008121440000000000000000000000000000000440204400a8000000000000000000000000000000020000000000000000000800000880000c11a0000000000000000000000000000000000000000100200400000200,0x30000200011080000000000004000000112950000000000000000080000000000000004000418018000000000000000000000000000400000400c002000020000e09204024809b10180400000000000000000000000000000081080120032728000002125c,0x400000000000000004000000020001000000000000000000000000101000044040224040080000000000000000000000008000040021104001080020001020024208011444c90000000000000000000400200000000000400934080191240000003d⟩⟩

private def row25_1 : RowInfo :=
⟨0x210,0xc60,0x10800,0xfffffffffffffc0fc0,5,⟨0,0x1000000400000000004000000000000000000084219400000000000000000000000000000000049004003c00000000000000000000000000000000000000000000000010000000088400080b14000000000000000000000000000000000000000004000000000000,0x80000140000000000e0000000000001001002012314000000000000000000000000000000040484428204000000000000000000000000000000000210000400000001040124400028028680040000000800000000000000000000080010030406162a2000000040,0x400000000000000000000000000000600009000000000002400008010000000000040000240408900000000002000000000040080000000000040010800a000a000220008a0045c090000000000000000500400001000000000000310080141a00000201d⟩⟩

private def row26_1 : RowInfo :=
⟨0x400,0x180,0x1000,0x30030c3000003c03c,0xc00c00000000003003,⟨0,0x80000010e2000000000000a80100000000000200423141809400000000002000040000020000004480800c881600000000000000000000000000001000000054010000000000010400040081900000000000000000000000000000000000000000000400000000000000,0x8000314001ad000040008106400020800412000a1c304029000000100000600180930021800500405460482021000000000000004000000000000400400000004000000045802020001005004e0008000000000000004000000000000000000000000000000000000000,0x402440102601004020050f40000010000988100400710448000000108006002024000012000080040a0058884000000000000020010000800040000100000000002842200a024100000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row27_1 : RowInfo :=
⟨0x408,0x3a0,0x1080,0xebaabae3aeff03f03e,0x400080100000001,⟨0,0x80000000000000004e0000000000010000000501c000000000000000000000000000000000040008880800000000000000000000000000000200000000000000010001200041200004040020000000000000000000000000000000000004100500080000000000,0x900000100000000010d0000000000800040201040f000000000000000000000000020000000044040c8490000000000000000000000000000104008000000000001100a2220411008002048880000000000000008020400000000000400080201010880000014d9,0x200000000010c00000001000000000000800000000000000000000000004000000000020008481a0000000000000000002000800000000000000000000600004040004800402404000a00000080000000000000000001001400402004240510040010003d⟩⟩

private def row28_1 : RowInfo :=
⟨0x410,0x5a0,0x1080,0x575575d345ff03f03c,0x800000001800000001,⟨0,0x8000000000040000000000460000000000000000000500d8000000000000000000000000000000000080000804000000000000000000000000000000400000000000000000000008400004040e00200000000400000000000000004000000000000080010a0000000150,0x80000000009c000000002080c000000000800400001000180000000000000001000000000004008040c84230640000000000000000000000000000200000000005000000010000085080492084904d0000000000000000000000000000080c1003240c04282000000141,0x8000000000040000000001050000000000800800000220840000000000001800000000401400080000010018980000000000000000000400040000000000000001000080000040400034604424002a000002000000001000000080000400000002100a05004400000038⟩⟩

private def row29_1 : RowInfo :=
⟨0x420,0x9a0,0x10800,0xffffffffffff03f03c,3,⟨0,0x4000040000000000c84000000000000000000012ca00000000000000000000000000000040000000020c00000000000000000000000000000000000001000000000000000800800484020004000000000000000000000000000000000008004200220000000040,0x40000c00000000000a4000000000810000000040de00000000000000000000000000000040000800c02b0000000000000000000000000000000000002001040000000a2000580424900e10ca000000000000000000000040000000080001400b0108200000058b,0x40000000000000000840000000000000100000000100000000000000000000000000000000000800101200000000000000000000000000200000000800000002000000020809244150050000000000000000000000000000000210000000001287084e00000009⟩⟩

private def row30_1 : RowInfo :=
⟨0x480,0x3c0,0x1080,0x2b0ab8eba000afcefe,0x808000000000000101,⟨0,0x40000000000000004c40000000080040000000113c00000000000000000000200004000000000000023c00000000000000400000000000000000000100400000000100012200040401041204000000080000000000000000400020000000000104200c00000001,0x100008f00000002000e80000000000100000000000400000000000010000000000090000000060200101e00000010000020100020000010000003020050050490200100002a4000053104008f000000100000000400000000000000080001040902a04400900001,0x4000220000000000000000000000000800100251050000000000000800000000000000480002000900880080000000000800000000000020001000008000000418000203202034014020000000000100000000400000008000001000000814008e005200000028⟩⟩

private def row31_1 : RowInfo :=
⟨0x490,0x7e0,0x1084,0x7f7bfdefe7f7bfdefe,0x808402101808402101,⟨0,0x40000000000000004200000000080000000000108000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000400040000000000000000000000000000400000000000000000000400000000,0x81000004408004c4000000000004000000300800000000000000000000000000000000440002002400001100001020000408000010000000000000010080001200000a4000030084000dc00000084000000440000000000000080201040800200100a00001,0x8000000300000000000000018000000001000000800000009000804200800000000000000800001200000000080010010000002040020340040240000004051201000404000008000028400000000100202004040000020⟩⟩

private def row32_1 : RowInfo :=
⟨0x4a0,0xbe0,0x10840,0xfffffffffffffffefe,0x101,⟨0,0x80000000000000000004040000000000000000000108000000000000000000000000000000000000000000800000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000800000000,0x84000000000010010000040c000000000000000000004000010000001000800900200000000000000800020000010000003000010050010a00000000000000510040080000000000010000400000000000000000000000900004400100001,0x2400000000000000000800000000000004000000001000000800000000000000000000001220000000880000010000000020002240040000000000000000000006000000000800000000000080204004000080008⟩⟩

private def row33_1 : RowInfo :=
⟨0x500,0x5c0,0x1080,0x170170d750005fc5fc,0x404000000000801,⟨0,0xc000100000000000044000000000000000000401c6000000000000000000000000000200040080048a1000000000000000000000000000000000000001000000000000202000040400140209000000000000000000000000000020000001000100080000000154,0x100000d00000000000e00002000008008008700806e000000000000000000000000040000c0060004c84a0000000000000000000000000000200000024011000001020a062010040ca0084821000000000002000008040050000000e00002420303002004102cd8,0xd0000002002100010001280000000000000000000000000080000008002000018000008000000010800000000100000000000080020000808000000000900411460006a000080000080000000000000000210400023002091100800010101⟩⟩

private def row34_1 : RowInfo :=
⟨0x508,0x7e0,0x1084,0x3fa3fad75aeb5fc5fc,0x801404088110202801,⟨0,0x480010000000000800200000000000000000004010400000000000000000000000000020024800040001200000000000000000000000000000200004040050000000001202400000000040800000000000000000000000000000000000000000100080000000000,0x50000000000009402010000202004800040030480e00020000000000000000080000000004804000d40580000000000000000800000000010500000204000000000000a27240010002020080000180000000204080084020000082000000803810008001c0024d9,0x2000000000080000000000000081000000000000000000000400080000400000000000000008000208804000404020500000000000000020000008000001000800403400006a030088801000000100020020000210408160082090100000110001⟩⟩

private def row35_1 : RowInfo :=
⟨0x520,0xde0,0x10840,0xfffffffffffffff5fc,0x801,⟨0,0,0x10000000010008a10000000200000000000004000000000000000000010000000000041000000c0020000000000000004000000000000000008000001002000000a260010040180080041000000000000000008000050000020800000000301400000400409,0x800000000000000000000400000000000000000000004000000004000000000100000000000000000000000001000000000000802200000000000020008020010000040000080000080000000200000000210000001000281000800100500⟩⟩

private def row36_1 : RowInfo :=
⟨0x600,0x9c0,0x10800,0xfffffffff000ffcffc,3,⟨0,0x100000000000000020400000000000800000008120940000000000000000000000000000000440800400a000000000000000000000000000010040000100000000000010100801000000080880000000000000000000000000000000000200000004200400000013,0x30000000002040000000000480000002050214000000000000000000000000000000000480418000000000000000000000000000000000400000a0400420200002010c508420800898640000000000000000000000000000080810011c0613282000109058,0x4000000000000000000400008000000000000000000000000010000000040a004080000000000000000000802000800000000000406000028000300020492021041000000000004020010000102000000140000040093c080122040010003d⟩⟩

private def row37_1 : RowInfo :=
⟨0x608,0xbe0,0x10840,0xfffffffffeebffcffe,0x100000001,⟨0,0,0x3080000000000000400000048000000210001000000000000400000000000000000000400041800000000000000000000100000000000140080080400000200002000040800000000800000004010000000000800000000420005000000005080001023048,0x100000080000000000010000000400000000000000000000000000000803000800000000000002100020000000000400000044000000000000020010000002000000140000040081c0001000400100039⟩⟩

private def row38_1 : RowInfo :=
⟨0x610,0xde0,0x10840,0xfffffffff5d7ffcffc,0x800000001,⟨0,0,0x80000100000000020c0000000000080040020000210000000000000000110000000000000000488420000000000000000000000000002000000000000200000000400000000420020000080040000000800000002000000000000080850010c0604282004109040,0x20000000004000000000000000000000000000000000080000000000000000000000000000000000000000400000000080100480000000000000010000800000000100002004400000000004400001205010000000010400000001100801200000002019⟩⟩

private def row39_1 : RowInfo :=
⟨0x800,0x280,0x1000,0xa00a00000a00a,0xa000280000021021,⟨0,0x3002050080430800408601018002008610020900035080210000000000101100004000009050021002000c010000000000000000000000000000004000000200001200008000000000408000000000000000000000000000000000000000000000000000000000000000,0x120402c00008f05000000010100000800800200401012802000000100004000000002000108000000004108000000000002008308000000010000000000000000000000000000000008000100000000000000000000000000000008040000000020000000000000000000,0x900000000000200000000000000000000000200000000000040000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row40_1 : RowInfo :=
⟨0x804,0x3a0,0x1080,0xc3a83a20ae3c02b02a,0x400080100000001,⟨0,0,0x100000400000000000000000000000000000000000200000000000000000002000004000080000000000000000000000000000000000000000000000000000000000000400000010120002000010000000000000000000000000100000000000000200000000000,0x10000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row41_1 : RowInfo :=
⟨0x810,0x6a0,0x1080,0x14704b08a15702b00a,0x8004000080000001,⟨0,0,0x100008800000000010000000000000000000000000200000000000000000800000000000000004000000000000000000200000000000000010000000100080000000000000000000000000000000000000000008000000000040000400020000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000⟩⟩

private def row42_1 : RowInfo :=
⟨0x820,0xaa0,0x10800,0xffffffffffff02b00a,33,⟨0,0,0,0⟩⟩

private def row43_1 : RowInfo :=
⟨0x840,0x3c0,0x1080,0xc0ae2a000c0ae2a,0x808000000000000101,⟨0,0x10000a0000880000c000010180000000000200000010001200000000000000000010010024000080100000204000400010000000000000000000000000000000001080001000000008000120080000400000000000000002040000000000000000000000200000000000,0x280004880000000001010000000000800800021a800000000000000000000000000804000080020000004002000000000200001000000000010000008000001008008000800008010100000000000001801000008000060000081000020030000000000000000000,0x800000000000200000000000000000000008200000100000000000000020000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000800000000000000000000000002000000⟩⟩

private def row44_1 : RowInfo :=
⟨0x850,0x7e0,0x1084,0x547d0be2a547d0be2a,0x808044090090220101,⟨0,0,0x800000000010000000000000000000002000000000000000000000800000000000000000000004000000000000200000000020000010000000000000000000000000000000000000000000000000000008000060100000000020000000000000000010000,0x100000000000000000000020000000000000000000000000000000000000000000000000008000000000004008000000000000000000000000000000000000000000800000000000000000000000002000000⟩⟩

private def row45_1 : RowInfo :=
⟨0x860,0xbe0,0x10840,0xfffffffffffff2be2a,0x101,⟨0,0,0,0⟩⟩

private def row46_1 : RowInfo :=
⟨0x900,0x6c0,0x1080,0x14a14a00014a14a,0x81000000081,⟨0,0,0x100b0000000001010000000100001080020880070000000000001800000200010c000092020000000008000000000010001010808000000000008000001000000000000000010800000000082002001000000000040000002000000010000040000040000000,0x100000000000000212000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000008000000000000000000000000000000000000000080000000000000000000000000⟩⟩

private def row47_1 : RowInfo :=
⟨0x904,0x7e0,0x1084,0xc3014a14ac3014a14a,0x108420081108420081,⟨0,0,0x100102000000000000000001000000800008000300020020000218020000000004000080020000000000000840004010001010008000000000000000000004000000400000000020000000000062000000000000000080002100000000000000000040000000,0x100000000200000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000808000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩⟩

private def row48_1 : RowInfo :=
⟨0x920,0xee0,0x10840,0xffffffffffff5eb14a,0x81,⟨0,0,0,0⟩⟩

private def row49_1 : RowInfo :=
⟨0xa00,0xac0,0x10800,0xfffffffff000fcafca,33,⟨0,0,0,0⟩⟩

private def row50_1 : RowInfo :=
⟨0xa04,0xbe0,0x10840,0xfffffffffe30fcafea,0x100000001,⟨0,0,0,0⟩⟩

private def row51_1 : RowInfo :=
⟨0xa10,0xee0,0x10840,0xfffffffff145fcafca,0x80000001,⟨0,0,0,0⟩⟩

private def row52_1 : RowInfo :=
⟨0x1000,0x480,0x1000,0,0x5005000005005,⟨0,0x100400c015101800004003a09a00008049030088b004ac5a000000120800168020040800814510e5302120a880300000040001100000000000000001100000290013300000000850045048211800040000040001000000000000000001000004011000401000000000000,0x940002911024122810640100000003280088c22c40102000040080004000124010000080840480010140004800004000100000080101c04220040100000c108121801000020083a100442011a000400000000000000000000000000000000100000000000000000,0x140000100000060100100000000000000080400001200000080000000020000400010000000440020040e00008000000000020000000008000000000400000000002000010000000000004001000000000000000000000000000000000000001100000000000000⟩⟩

private def row53_1 : RowInfo :=
⟨0x1004,0x5a0,0x1080,0x430005004430005004,0x800000001800000001,⟨0,0x80002400000000000400000000000100002000095000000000000000000000000000000401400000900a00000000000000000000000000000000000000000010004100001000083000068814000000000000000000000000000000000000010001200000020553,0x4000000000000010020000000000010000000000c2000000000004000000000000120800084000111806000000000000000000000010000000000004000100304088400008010cc0022008b20000100000000000000000400000000000810500a710480000205a,0x4000010000000000000000000000000000000000000000000000000000000000000000040000000000040000000000000000000000000000000000000200000000000000000c320000204c41000000000000000000000000000004000000011200018a00000100⟩⟩

private def row54_1 : RowInfo :=
⟨0x1008,0x6a0,0x1080,0x8200100100a005000,0x8004000080000001,⟨0,0x80000000000008004e4000000000410000000040000000000000004000000001000000010000185a820e0000000000000000002000000000000000000001000004008808004084803402003d000000000000000000000040000000200000000b00616800000200,0xc4000800000000000000040100000000000000400000000000000000808004098880000000000000008000000000000000000080000000000000c000040240006205118000000000080400000000000400400002803010b87014000020235,0x100000000000000000000000000000000000000000000000000000000000000040000040028000a0000000008000000000000000000000000000000090020000000000a000029004000000000000000000000000000000000004000010081014e00000000⟩⟩

private def row55_1 : RowInfo :=
⟨0x1020,0xca0,0x10800,0xffffffffffff005000,5,⟨0,0x40000000240000000010404000000000000000000000c200000000000000000000000000000040400040800c0000000000000000000800000000000200000000000000018000080088310002880100000000000000000000000000000000000c040001022800003041,0x800c400000000001001000000002000000000000000000000000000000400000409c08000000000000000000000000000004430100000000400000000201481c201022090000000000000040000000000010000008010114090110280010038b,0x30000000000000000000000000000000044000800040000000000000000000000000000000000008000001000000000000c100100020441000000000000000080000000000000000000011105000800000148⟩⟩

private def row56_1 : RowInfo :=
⟨0x1040,0x5c0,0x1080,0x404000000404,0x404000000000801,⟨0,0x800000000000004001000d4000000000000000204000d000000000000000000000000000081000000000002c000000000000000000000000000000400000000100100000801000c0248100826832000000000000000000400000400000080000040503020000202180,0x40100000001012c400000000000080003000b500000000000000000000000080108000029021000800000000000000000000000000000000000000000000000200004006c204003024088000080000000400080000000082000000040000084070200000336,0x10000000800010000000000000100000000000000000000000000000000400008000200000000000000000000000002000000000000000010000000000004000101220810000000000000000000000000000000000000000081012000000044⟩⟩

private def row57_1 : RowInfo :=
⟨0x1048,0x7e0,0x1084,0x202801404202801404,0x88404801088404801,⟨0,0,0x100000000200c40000000000000000000000000000000000000000000000000000000000040008000000000100000000000000000000000000000000000000000000040000010024008000000208004000080204004000000000000800200010000000000,0x8000000000000000000000000040000000000000000000000200000000000000108000010000000000000000000000000000000000000000203014000000000⟩⟩

private def row58_1 : RowInfo :=
⟨0x1060,0xde0,0x10840,0xffffffffffffc05404,0x801,⟨0,0,0,0⟩⟩

private def row59_1 : RowInfo :=
⟨0x1080,0x6c0,0x1080,0,0x81000000081,⟨0,0x1000b8010ac00000003011800000000006030c4880203f200001000000a8020020250002c80008160410028e500010040008000000001020020010a4000130008001000450042200009393686b8a0010820000100008002060158042920420028030641630814012142,0x10004200000002041080000000102110010030220430000000000000000000c024810000010010040881600080000000080000040000040000930810048c04005408104804040287012004800000000000000010000000800110084108001142c05114e00140122,0x10000000000000000001000400100000000000000000000000000004000440000000400000000000000000000000000008010000000000010000000000000324141024001000000000000000000000000000000000008001205004000000108⟩⟩

private def row60_1 : RowInfo :=
⟨0x1084,0x7e0,0x1084,0,0x810204081810204081,⟨0,0x40002a0008c000001000110004100000040304c08024340001800000000002008024000280400014001402820084000000282020000010200000102400000404800100045000000000931150288040c2000090800048002020058002820400020810005010008034942,0x4000488100000404300000000010000001803002442000020080080000000000208120000184000000806000a000000000620000020000000013c80004000001120800400600048400000082010010c002000000000100040000094000481050005108882002002,0x800000040000001000400000000000000000000000000000004000000000000401000000000000000000000000000000000002000000200000000004220101004401000000000000000000000400000004006000001000020000000140⟩⟩

private def row61_1 : RowInfo :=
⟨0x10a0,0xee0,0x10840,0xffffffffffff285000,0x81,⟨0,0x40080000240000000120080008000000000000000000c2000000000000000000008000000c0000000000800500000000000000000000000020000200000000000000000100000000803102820080000000000000000000080000000020000008150005020004003000,0x200000000000080000000000018010000000c000000000018000000004000000000000000000800000000080080002804000200000000501010008000000801000000000002010000080000000000000011000000010110004000000140801100800142102,0x80200000000000000000000000040000000400000000000000000000000000008000000002000000000000000002100100020400000000000010000080000000000000000000001001020000000108⟩⟩

private def row62_1 : RowInfo :=
⟨0x1200,0xcc0,0x10800,0xfffffffff000fc0fc0,5,⟨0,0x8000000000400000000004000000000000000002080295000000000000000000000000000000440400010002c00000000000000000000000000000000000000000000004080100801089000045994000000000000000000000000000000000002000180200000000203,0x12000000080002000000020000500000000295000000000000000000000000000008000480001001c0000000000000000000000000808000000008000002000214c00084024a01002183000001000000800000001000080020008080b04079b02200010020c,0x4000000040000100000000000000000000000000100040044001000080000000000000000000000008000000000100020080020000000004a00803000480400000000002000000400200000000400400800000101200000004c⟩⟩

private def row63_1 : RowInfo :=
⟨0x1204,0xde0,0x10840,0xfffffffff400fc0fc4,0x800000001,⟨0,0,0x12000020180000000000020000100000000084000804000100000000000000000088000400000000400000000080000000020400001080000000400200020000840000900048000800810024000000280000000001000000610200001000001000000080048,0x200000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000004001000000000000000004a208000008800000000000410008000000000000004004008000000000000000040⟩⟩

private def row64_1 : RowInfo :=
⟨0x1208,0xee0,0x10840,0xfffffffff000fc0fc0,0x80000001,⟨0,0,0x10008000000000800040040000000008104800000004000400000000000000000008000000084000000000000008000000000000008004008002000020000c000040248010000000000090000048002000011000400400002809000385000000020240,0x80400000000001000000000000800000800000000080000004000000000000000001000200800200000000002000020000000000000000000000000002000000000004008040401012400000040⟩⟩

private def row65_1 : RowInfo :=
⟨0x2000,0x880,0x10000,0xfffffffff000000000,0x3f03f,⟨0,0xc01108005453012000f0540888301445062209881610c5294002e6001580101010581242d22100100980004002000818c00900040000208000401004180022c0019004800800850048044081b00000000002000000100001000000000000000011000400000000000000,0x80a008c00003208002200005001029080500000814304001000008800024008000000090000400000c0000100000000000400440004000000000240000301002400810000020200008221104040108000000000001000000000020000000000000000000000000000000,0x40000000000400000000000800000200003000000000000000002000000000000000000020040200000000000000000000000000000000020000000000200000000000000000000801000000000000000000000000000000000000000000000000000000⟩⟩

private def row66_1 : RowInfo :=
⟨0x2002,0xf80,0x10001,0xfffffffff000000000,0x3f03f,⟨0,0x30000000120210014000140080000081000000002004208000510040044181a00425400880000020104000068200060040ba60b518099e100420a3c8802882444b48220628c01008100200010012409d8060c040084809088008208409900642281600084210000c,0x3200004000000001800810000000020040000008400000202000040800000000000000040000100800820000002010200200a0000108004c040801002200281104800000114000000000000000000098000040082000000400a0101170d280000013d,0x10000000000010000010000000000000000000000000022040000000100000001000000000000000008000008108000000000000001000000000004000002200000000000000040000104000100000004b0⟩⟩

private def row67_1 : RowInfo :=
⟨0x2004,0x9a0,0x10800,0xfffffffff00003f03c,3,⟨0,0x80001000000010100c400000000000000000000910000000000000000000040100000000000c005014020000000000000000000000000000000100000000000000000a0010402c04040c0038000000000000000400000200000000001100100984080000000108,0x88000000000000000802001002000000000000000020000000000000000c00001800000000000000000000000040000000000010811000002000000211800080000500020000000000000000000000000000000040002850a1006800000018,0x2000000000000000000000000000100000004000000000000000000000000000000000000000000000000000000000010000000040080048a0002000000000000000000000000000000000000010000014000000010⟩⟩

private def row68_1 : RowInfo :=
⟨0x2008,0xaa0,0x10800,0xfffffffff00003f00a,33,⟨0,0x80000800000000080008100a400000000001001000040508000000000000000000000002000800080410405000000000000000000000004000002000000000000440002010000011400c00a40e08b1000100080000010000000400000000000003080800004800101000,0x100000000108800000000000000000000081000000000000000000000000000000000000000580000000000000000000000000000000000000880500000a00000020702108144004c010000000000002002100000000000040000020000a6814000000448,0x8000000000000000000000000000000000000000802000000000000000000000064000810000000000000000000000000000000000000000080014000000004⟩⟩

private def row69_1 : RowInfo :=
⟨0x2010,0xca0,0x10800,0xfffffffff00003f000,5,⟨0,0xc0001000000001000c00000000000000000204080a000000000000000080000000020800080c10100002000000000000000040000000000004000000814000000010480a01102245002a0998000000000000000000000000000204000503140580080000000048,0x80000100000000100d000000000000040000004802000000000000000000000000000000000c004040000000000000004000000000000000000000080000000000000002000200416080450900000000000000000000000000000000400a811100880200000041,0x400000000000000000000000000000000000000000000000000000008000008000200000000000000000000000000000000000000000000000000000000000040820111000000000000000000000000000000000000000080004000000050⟩⟩

private def row70_1 : RowInfo :=
⟨0x2040,0x9c0,0x10800,0xfffffffff00000003c,3,⟨0,0x800000000100000001000f400000000001000002040406000000000004000000000000100800000004001080000000000000000000000000000002400000004000102000008b008000540c2e0b1b000000000000000000000000000000000083300002004a04300480,0x40100000000000c00000000000000000200000200000000000008000004000011004000000000480000200001000000000000040008000000000000000100000010820004005107010180000000000000000000008000008004000002800084000a0000044c,0x400000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040020811000000000000000000000000000000000000000080004000000000⟩⟩

private def row71_1 : RowInfo :=
⟨0x2048,0xbe0,0x10840,0xfffffffff00003b03e,0x4001,⟨0,0,0,0⟩⟩

private def row72_1 : RowInfo :=
⟨0x2050,0xde0,0x10840,0xfffffffff00001703c,0x20001,⟨0,0,0,0⟩⟩

private def row73_1 : RowInfo :=
⟨0x2080,0xac0,0x10800,0xfffffffff00000000a,33,⟨0,0x8400011000000800006400000000400001000043116000000000000000000001000400800080080401000000000001000010000000000000800400014c00100000140080001002c1524945a2b000000000000000880a04040000200000900040580000000000348,0x4004010000004000040000000000000000040005030000000000000000000000000000200004040018000000000000000000000004000000000000040000000000002000044020c120044c030000000000000000000000000004040000000111a3814200400321,0x8040000000000000000000000000000000000000002000000000000000000128004000401000000000000000000000000000001000000000080004000000000⟩⟩

private def row74_1 : RowInfo :=
⟨0x2084,0xbe0,0x10840,0xfffffffff00003802a,0x4001,⟨0,0x8000100000008000060800000000400000000001000200000000000000000000000000000000804010000000000000000100000000000000004000000001000001000a0000002c14040000280000000c0000000800400240000008000900000180000008000308,0x40000000000000400000080200100200000000000400002000000000000000000000180000000000000000000000004000000000000000000000000000000100008000000000008000000020800004000000000400004000091081000000400020,0x4000000000000000000000800000000200000000000000000000000000000000020000028004000000000000000000000000000000000003004000001000000000000000⟩⟩

private def row75_1 : RowInfo :=
⟨0x2090,0xee0,0x10840,0xfffffffff00000500a,0x2001,⟨0,0x800040001000000000800400000020600000100204500000000000000400000000000000080008040000000010000000000800000000000000080040001480010000000048000110220500000808001000000002000000900000000600000900140580000000401040,0x40800400002000000004000000400000000000000000004000000000000000040000000000000000002040000000000000000000021000000000001000000000004020000409000200000000020000200000000002004000811100000000001001,0x8000000040000800000000000000000000000000000000000800000000000000000800001000000000000000000000000000000000000000080004000000060⟩⟩

private def row76_1 : RowInfo :=
⟨0x2100,0xcc0,0x10800,0xfffffffff000000000,5,⟨0,0xc0000100001800100a000000000400040000207932000000000000008000050000020000000000400482000000000000000000000000000000000000004100000012080801c82c04042e09b900000020000400140010000400000000000104010008400010030c,0x800000040100000000108800000000040000000000181200000000000000000000000000000000000000080000000000000000000000040000000000000080100000a0000002134610004c210801000000000000000000000000200000000008201100096800000099,0x200000000000000000000000000000000000800000020100000000000000000000000000000000000000002000000000000000002000004800502000000000000000000000000000000000000010000010000000000⟩⟩

private def row77_1 : RowInfo :=
⟨0x2104,0xde0,0x10840,0xfffffffff000010004,0x20001,⟨0,0x80000000000008009008000000000000000000000010000000000080000010040006000000000800000000000000001000000000000000000000001000004000000100080000402004040c0108800000100000000400000000900000140000100100080021048000,0x2000100800000000000000000000100200040000000000000000000000000000000000080080000000090000000000000080408000000080100000200000001000000000000000000000000000000000002000000000000000081000007000000010,0x10000000800000020000000000000000000000000000000000000000800000000000000000000000004800100000000000000000000000000000000000000040000010000000000⟩⟩

private def row78_1 : RowInfo :=
⟨0x2108,0xee0,0x10840,0xfffffffff000000000,0x2001,⟨0,0x400000000000a0880100200000000000004100004010000000000000000000000000200000000000040040000000000000000000000000000a002000000004400002010000001000c00840e08b1000100000000011000000400000000000001080000004104100000,0x108000000004000000000000001000000000000000002004000000000008000000000000000000000000000000000000000000000000100000a00000020146100044000801000000400400000000000202200000040000000000004000000008,0x400000000000000000000008000000100000000020000040004000000000008000000000000000000000001002000004000400000000000000000000000000000000000000000000000020000000⟩⟩

private def row79_1 : RowInfo :=
⟨0x4000,0x900,0x10000,0xf3cf3cf3c,0xc30c30c3,⟨0,0x80090000210001000012200000200004000008040105010020000600004a00000120004100200008060588160000000000000000000004000000000000004001010080801001062c004051100000000000000000000000000000000000000000000000000000000000,0x100000640000000010640802004001800088020002001010000680001000001010000004c004c00381408000424048000400140001000000200001000020008000101300020012200044a0110000000000000004000000000004000000000000000000000000000,0⟩⟩

private def row80_1 : RowInfo :=
⟨0x4001,0x9e0,0x10001,0xf3cf3cf3c,0xc30c30c3,⟨0,0x14000b8000000010004000000000400000000003a0b00000000000000000004000000000008440000000000000001000000000000000008000000020402000830000020002800102102000002000400000000000800008420000000000040009018134e00000036,0x20600000000000000082000000000000000000000000000000000000000000a00800e00000000000000000000000080020000000000000000800800800009002054a08c15000000000000000000000000000002000000001000014400000432,0⟩⟩

private def row81_1 : RowInfo :=
⟨0x4008,0xb20,0x10800,0xfffffffbe,65,⟨0,0,0x40000440000000000800000200005000000000000000000000010000000000000830140400000000000000000000000000000000000800000000800000020002328050a2411500000000001000000000000000000100600201020020c0000004f0,0⟩⟩

private def row82_1 : RowInfo :=
⟨0x4010,0xd20,0x10800,0xfffffff3c,65,⟨0,0,0x400000000000400000000000000000000081000000000000000000000000000000400080800900200000000000000000000000000000000060800200000010000021000320064424447000000000000008200000010010012000000050400230000000100,0⟩⟩

private def row83_1 : RowInfo :=
⟨0x4080,0xb40,0x10800,0xfbcffcffe,0x40000001,⟨0,0x80000100000001004200000000000020000004261f0000000000000000000420000008000044004008ac000000080400000000000000000000008014000400102040040322000819055698ab000000000000000000000100000000000000849290830800100142,0x400000000000240000000000000000000004200000000000000000000000000000008440220800e0000000000000000000000008000800000000020000021000000080200a14880884300000000000000800000000001000000408005048021c400002102,0⟩⟩

private def row84_1 : RowInfo :=
⟨0x4090,0xf60,0x10840,0xfffffdffe,0x2001,⟨0,0,0x2000000004000020000000000000c0010020000000000000000a000000000000000000000400000800200000200002000000000000000008000060810200000001000000000000060400045200000000010000000000010010010000000050400210020000100,0⟩⟩

private def row85_1 : RowInfo :=
⟨0x4100,0xd40,0x10800,0xf3cffcffc,0x40000001,⟨0,0x800001000000001047000000000000000000012016000000000000000000006000000004004c004408aa00000000000000000000000000000000000000000000200120002288283101465bb400000000800000000000000400802000000204128280820000010c,0xc00000000004400000000000000000020001000000000000000000000000000000000000a08040e000000000000000008000000000000000200000000008000000202060000442849160000000000100002000000000000000060000512800090000004c4,0⟩⟩

private def row86_1 : RowInfo :=
⟨0x4108,0xf60,0x10840,0xfffffcffc,0x2001,⟨0,0,0x40004000000000000000000200005000000000000000000000000000000000040818040400000000000000000a00000000000000000000000000800000020102000140280110000000000410000200000000000001002002010280000000000440,0⟩⟩

private def row87_1 : RowInfo :=
⟨0x4800,0xb80,0x10800,0xf3cf3ef3e,0x1001,⟨0,0,0,0⟩⟩

private def row88_1 : RowInfo :=
⟨0x4810,0xfa0,0x10840,0xf7ff3ff3e,0x80000001,⟨0,0,0,0⟩⟩

private def row89_1 : RowInfo :=
⟨0x4900,0xfc0,0x10840,0xf3cf7ef7e,0x81,⟨0,0,0,0⟩⟩

private def row90_1 : RowInfo :=
⟨0x5000,0xd80,0x10800,0xf3cf3cf3c,0x1001,⟨0,0x8400001000000800001000800100000000200400912000000000000000000008000000004000004400a8c0000000000000000000000000000000000004000000000010001108008180404d1bf000000000000000000000000008020000003001200824a000001b0,0x40000000040000240000000000080000002005000000000040000000000000000000808000230800e0000000000000000000020010000000000080000000080000082000002a01400051000000000000000000000000000000000000200068013c000000512,0⟩⟩

private def row91_1 : RowInfo :=
⟨0x5008,0xfa0,0x10840,0xf3ef3df3c,0x80000001,⟨0,0,0x20000000000400000400000004000000000000010000000000c0000002000010010004800000020000400000000000000010000000100000000000002000000240008000000028010800110000000000000002020001000000401200042000280004000020030,0⟩⟩

private def row92_1 : RowInfo :=
⟨0x5080,0xfc0,0x10840,0xf3cf3cf3c,0x81,⟨0,0,0x20000000000000000000000006004041000000042000000000c0000000004000010000008000020000600000220002040004004200000000000010800000000209000000000002000c00000000000000000010020000010010000000000000400014400000102,0⟩⟩

private def row93_1 : RowInfo :=
⟨0x8000,0xa00,0x10000,0x28a28a28a,0x861861861,⟨0,0xa0a0010604266490626237880090290c011888089f3b44a0090500886c2001026001029811406e442b0a09c80601280320083100940a4020418300991400089030810090880080066f40c0d8a00440000000000000000200000000000002004000000001040000000000,0,0⟩⟩

private def row94_1 : RowInfo :=
⟨0x8001,0xae0,0x10001,0x28a28a28a,0x861861861,⟨0,0x80044205880002000000c44000202000010410010010100000000000040000000401000000000840000000004000040180044008008200000800000202140200083022002022300090200000000200000040043102c11020103200c415ac21480d528403a4200821b6,0,0⟩⟩

private def row95_1 : RowInfo :=
⟨0x8004,0xb20,0x10800,0xaebaebaaa,65,⟨0,0xc00024000000000202400000000009040020004c10000000000000000000040000000440044400089c0a0000000000004000000000000000800010001010081001000a08014014a1746a8d99000000000000000000000000000000000002805385390400000153,0,0⟩⟩

private def row96_1 : RowInfo :=
⟨0x8010,0xe20,0x10800,0xaebaeb28a,65,⟨0,0x400024000000000046000000004080020000100852000000000000000000040012000400000c00301c040000000000000000400020000000000000000010000021000a00084224253448096900800000000000010000000000001120440008552438540000013a,0,0⟩⟩

private def row97_1 : RowInfo :=
⟨0x8040,0xb40,0x10800,0xa8aacaaea,0x40000001,⟨0,0x8000000001000000000000cd40000004008000000011105200000000000000000000000002001000080030502600000000000000000000000000000000001000400000202112000c492405540be86e00000000000000000000000000000008048024050828c000000780,0,0⟩⟩

private def row98_1 : RowInfo :=
⟨0x8050,0xf60,0x10840,0xaebacbaea,0x20001,⟨0,0,0,0⟩⟩

private def row99_1 : RowInfo :=
⟨0x8100,0xe40,0x10800,0x28aacaaca,0x40000001,⟨0,0xc00024000000003007400000000080001004205882000000000004000000010010100000000c0a29ccaa0000000040000002000000000800000004400140080005314228210026253043c51d00000020000480040400000080800200060a2d100809e200c02555,0,0⟩⟩

private def row100_1 : RowInfo :=
⟨0x8104,0xf60,0x10840,0xaebacaaca,0x20001,⟨0,0x400024000200009000400000000004000020000880000000000080008000040010000408040408218808000440004000000a010410000006000011080340000005000020000010402080010d20020000000821248000101083000000000a001080090000c00411,0,0⟩⟩

private def row101_1 : RowInfo :=
⟨0x8400,0xb80,0x10800,0x28a2aa2aa,0x1001,⟨0,0x80000000002c00000000008c40000000018480080210104200040080000000000001400000000008040a281a2c000000010000000140000000000080000440801000100331000009092424a4ca882500000000000000000000001000040100004205150528e2000015eb,0,0⟩⟩

private def row102_1 : RowInfo :=
⟨0x8410,0xfa0,0x10840,0x2eb2ab2aa,0x800000001,⟨0,0x800000000024000028000084000000004080800002100040000008800000000000000000000400000488201a048010000000000001400000240000000001000010000000010000080224242448882100800004040000000000220040000120400200140428408000012a,0,0⟩⟩

private def row103_1 : RowInfo :=
⟨0x8500,0xfc0,0x10840,0x28a2ea2ea,0x801,⟨0,0x80000400000100800c4204000020840008000000820000000000040000000000001000010004802808080000a0002000000000000000042400002400010000000511000000028624a0e2800100020001020080022400105000000000004a011000186000422541,0,0⟩⟩

private def row104_1 : RowInfo :=
⟨0x9000,0xe80,0x10800,0x28a28a28a,0x1001,⟨0,0x40002000000000104440000000000104180400485200000000000000000000400400000409400028922b000000000100000100000000004080000210904000002001800219c924c14403a8fc0000000000000000000080002000000400008d01212150000014d5,0,0⟩⟩

private def row105_1 : RowInfo :=
⟨0x9004,0xfa0,0x10840,0x2aa28b28a,0x800000001,⟨0,0xc00020000040400202000000040001040020004c1000000000000000000000000000004040400008940b000000040000000000000000000080001010806000108401080011400481440288bc000000000000000000000000200400040000810181210000000651,0,0⟩⟩

private def row106_1 : RowInfo :=
⟨0x9040,0xfc0,0x10840,0x28a28a28a,0x801,⟨0,0,0,0⟩⟩

private def row107_1 : RowInfo :=
⟨0x10000,0xc00,0x10000,0,0x145145145,⟨0x177330d2514c865a0c226011180931941833219c5931a800100183028000a98200a0a034801a00080034100004000000010028000000000020000004000000300081080000000400000010800000000450020000000008000020100000900400000000000000000000000,0,0,0⟩⟩

private def row108_1 : RowInfo :=
⟨0x10001,0xce0,0x10001,0,0x145145145,⟨0x90402b0094af1a0053804d0020300c8f12d008009b400036000283c10050011201500481bc50421233800c21000b49084600439800305189880201003c00800080820d1094008040084081200820001828438019001000030408880c3080020030022040240052014000,0,0,0⟩⟩

private def row109_1 : RowInfo :=
⟨0x10004,0xd20,0x10800,0x145145104,65,⟨0,0,0,0⟩⟩

private def row110_1 : RowInfo :=
⟨0x10008,0xe20,0x10800,0x145145000,65,⟨0,0,0,0⟩⟩

private def row111_1 : RowInfo :=
⟨0x10040,0xd40,0x10800,0x100140144,0x40000001,⟨0,0,0,0⟩⟩

private def row112_1 : RowInfo :=
⟨0x10048,0xf60,0x10840,0x145141144,0x4001,⟨0,0,0,0⟩⟩

private def row113_1 : RowInfo :=
⟨0x10080,0xe40,0x10800,0x140140,0x40000001,⟨0,0,0,0⟩⟩

private def row114_1 : RowInfo :=
⟨0x10084,0xf60,0x10840,0x145140140,0x4001,⟨0,0,0,0⟩⟩

private def row115_1 : RowInfo :=
⟨0x10400,0xd80,0x10800,0x4004,0x1001,⟨0,0,0,0⟩⟩

private def row116_1 : RowInfo :=
⟨0x10408,0xfa0,0x10840,0x45005004,0x100000001,⟨0,0,0,0⟩⟩

private def row117_1 : RowInfo :=
⟨0x10480,0xfc0,0x10840,0x44044,0x101,⟨0,0,0,0⟩⟩

private def row118_1 : RowInfo :=
⟨0x10800,0xe80,0x10800,0,0x1001,⟨0x88c05dc28fbd02437191b2ef400822140581e20a77f77fff046084a602256ed994a5f935574efe6cccb6ffdabf20200009140246418010040048111b438255f3552b32abe3b7bfbeed3cfddfffffff0004882aa0044c0b8078c52548a07489d7cbb59f9fbbee04b02fff,0,0,0⟩⟩

private def row119_1 : RowInfo :=
⟨0x10804,0xfa0,0x10840,0x4001000,0x100000001,⟨0,0,0,0⟩⟩

private def row120_1 : RowInfo :=
⟨0x10840,0xfc0,0x10840,0,0x101,⟨0x80ccb8da63b4b01e6dd9b2ee5f4ce0246ccda63a62175fdafb854c90fda464c5f0149136564dcd4d4c987bde0fd496f7a4f93c67ffcfae7077f5feb7c37f3cbf774d72e5d9cf2e195fbef7f6ee8dfda2d39c5d66fbe7fffcf93652f3463fbc7d4fdddfa57b7daddeb77b,0,0,0⟩⟩

private def data1 : Data :=
⟨[
(0xba9876543210,0x107b9ac5a928398a418820),
(0xb9a876543210,0xf839ab62927418a320820),
(0xba8976543210,0x1073dac52d2831ca410c20),
(0xb8a976543210,0xe83daa62d2641ca220c20),
(0xb98a76543210,0xf741ab53127320a311020),
(0xb89a76543210,0xe7c1aa5b1263a0a219020),
(0xba9867543210,0x107b928399ac5a8a418820),
(0xb9a867543210,0xf83927419ab628a320820),
(0xba8967543210,0x1073d2831dac52ca410c20),
(0xb8a967543210,0xe83d2641daa62ca220c20),
(0xb98a67543210,0xf74127321ab530a311020),
(0xb89a67543210,0xe7c1263a1aa5b0a219020),
(0xba9875643210,0x107b9ac5a8a41892839820),
(0xb9a875643210,0xf839ab628a32092741820),
(0xba8975643210,0x1073dac52ca410d2831c20),
(0xb8a975643210,0xe83daa62ca220d2641c20),
(0xb98a75643210,0xf741ab530a31112732020),
(0xb89a75643210,0xe7c1aa5b0a2191263a020),
(0xba9857643210,0x107b8a4189ac5a92839820),
(0xb9a857643210,0xf838a3209ab6292741820),
(0xba8957643210,0x1073ca410dac52d2831c20),
(0xb8a957643210,0xe83ca220daa62d2641c20),
(0xb98a57643210,0xf740a3111ab5312732020),
(0xb89a57643210,0xe7c0a2191aa5b1263a020),
(0xba9865743210,0x107b928398a4189ac5a820),
(0xb9a865743210,0xf83927418a3209ab62820),
(0xba8965743210,0x1073d2831ca410dac52c20),
(0xb8a965743210,0xe83d2641ca220daa62c20),
(0xb98a65743210,0xf74127320a3111ab53020),
(0xb89a65743210,0xe7c1263a0a2191aa5b020),
(0xba9856743210,0x107b8a418928399ac5a820),
(0xb9a856743210,0xf838a320927419ab62820),
(0xba8956743210,0x1073ca410d2831dac52c20),
(0xb8a956743210,0xe83ca220d2641daa62c20),
(0xb98a56743210,0xf740a311127321ab53020),
(0xb89a56743210,0xe7c0a2191263a1aa5b020),
(0xb765a9843210,0xd4960c411eb38dca30801),
(0xb675a9843210,0x969608611e758dc650801),
(0xb756a9843210,0xd2a60c221eb19dca11801),
(0xb576a9843210,0x56a604621e359dc251801),
(0xb657a9843210,0x92b608231e71adc612801),
(0xb567a9843210,0x54b604431e33adc232801),
(0xb7659a843210,0xd495eb38e0c411ca30801),
(0xb6759a843210,0x9695e758e08611c650801),
(0xb7569a843210,0xd2a5eb19e0c221ca11801),
(0xb5769a843210,0x56a5e359e04621c251801),
(0xb6579a843210,0x92b5e71ae08231c612801),
(0xb5679a843210,0x54b5e33ae04431c232801),
(0xb765a8943210,0xd4960c411ca309eb38c01),
(0xb675a8943210,0x969608611c6509e758c01),
(0xb756a8943210,0xd2a60c221ca119eb19c01),
(0xb576a8943210,0x56a604621c2519e359c01),
(0xb657a8943210,0x92b608231c6129e71ac01),
(0xb567a8943210,0x54b604431c2329e33ac01),
(0xb7658a943210,0xd495ca30a0c411eb38c01),
(0xb6758a943210,0x9695c650a08611e758c01),
(0xb7568a943210,0xd2a5ca11a0c221eb19c01),
(0xb5768a943210,0x56a5c251a04621e359c01),
(0xb6578a943210,0x92b5c612a08231e71ac01),
(0xb5678a943210,0x54b5c232a04431e33ac01),
(0xb76598a43210,0xd495eb38dca30a0c41001),
(0xb67598a43210,0x9695e758dc650a0861001),
(0xb75698a43210,0xd2a5eb19dca11a0c22001),
(0xb57698a43210,0x56a5e359dc251a0462001),
(0xb65798a43210,0x92b5e71adc612a0823001),
(0xb56798a43210,0x54b5e33adc232a0443001),
(0xb76589a43210,0xd495ca309eb38e0c41001),
(0xb67589a43210,0x9695c6509e758e0861001),
(0xb75689a43210,0xd2a5ca119eb19e0c22001),
(0xb57689a43210,0x56a5c2519e359e0462001),
(0xb65789a43210,0x92b5c6129e71ae0823001),
(0xb56789a43210,0x54b5c2329e33ae0443001)
],
[
row0_1,
row1_1,
row2_1,
row3_1,
row4_1,
row5_1,
row6_1,
row7_1,
row8_1,
row9_1,
row10_1,
row11_1,
row12_1,
row13_1,
row14_1,
row15_1,
row16_1,
row17_1,
row18_1,
row19_1,
row20_1,
row21_1,
row22_1,
row23_1,
row24_1,
row25_1,
row26_1,
row27_1,
row28_1,
row29_1,
row30_1,
row31_1,
row32_1,
row33_1,
row34_1,
row35_1,
row36_1,
row37_1,
row38_1,
row39_1,
row40_1,
row41_1,
row42_1,
row43_1,
row44_1,
row45_1,
row46_1,
row47_1,
row48_1,
row49_1,
row50_1,
row51_1,
row52_1,
row53_1,
row54_1,
row55_1,
row56_1,
row57_1,
row58_1,
row59_1,
row60_1,
row61_1,
row62_1,
row63_1,
row64_1,
row65_1,
row66_1,
row67_1,
row68_1,
row69_1,
row70_1,
row71_1,
row72_1,
row73_1,
row74_1,
row75_1,
row76_1,
row77_1,
row78_1,
row79_1,
row80_1,
row81_1,
row82_1,
row83_1,
row84_1,
row85_1,
row86_1,
row87_1,
row88_1,
row89_1,
row90_1,
row91_1,
row92_1,
row93_1,
row94_1,
row95_1,
row96_1,
row97_1,
row98_1,
row99_1,
row100_1,
row101_1,
row102_1,
row103_1,
row104_1,
row105_1,
row106_1,
row107_1,
row108_1,
row109_1,
row110_1,
row111_1,
row112_1,
row113_1,
row114_1,
row115_1,
row116_1,
row117_1,
row118_1,
row119_1,
row120_1
],
pack1, 849,
#[0x1fbf31dd79ffd77c3fbe7b1ffc212201527fdc88ed7fffb7f2500009602245e1900ab502915086cc04e5e3ddef60080a2012000001308002411580c0841804cc8510082ebe19aa33bef2ff9f7bb7dff00008000000000822000001000002000408b351c1fa96a001027ff,0x1f2e01d45044541032220118540000010001100080410d86000000080000002000021400000000040000220500200000000000000010000000000000000000000000000002180810009008000080100000000000000000000000000000000000000000000000000000402,0x122000104000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1f9f31fc295f725a252a6395fe030064b901058841fdbaeaf000082800004002000050090dc2800124440477a2e00000000000000000000840000010000001480413830a08020813a4d3d645b87feb600000000000000000000002000000480000100168502420000002a,0x1d04108000003000000000000a0200000800000000000800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0]⟩

private def group0_1 : List RowInfo :=
[
row0_1,
row1_1,
row2_1,
row3_1,
row4_1,
row5_1,
row6_1,
row7_1
]

private def group8_1 : List RowInfo :=
[
row8_1,
row9_1,
row10_1,
row11_1,
row12_1,
row13_1,
row14_1,
row15_1
]

private def group16_1 : List RowInfo :=
[
row16_1,
row17_1,
row18_1,
row19_1,
row20_1,
row21_1,
row22_1,
row23_1
]

private def group24_1 : List RowInfo :=
[
row24_1,
row25_1,
row26_1,
row27_1,
row28_1,
row29_1,
row30_1,
row31_1
]

private def group32_1 : List RowInfo :=
[
row32_1,
row33_1,
row34_1,
row35_1,
row36_1,
row37_1,
row38_1,
row39_1
]

private def group40_1 : List RowInfo :=
[
row40_1,
row41_1,
row42_1,
row43_1,
row44_1,
row45_1,
row46_1,
row47_1
]

private def group48_1 : List RowInfo :=
[
row48_1,
row49_1,
row50_1,
row51_1,
row52_1,
row53_1,
row54_1,
row55_1
]

private def group56_1 : List RowInfo :=
[
row56_1,
row57_1,
row58_1,
row59_1,
row60_1,
row61_1,
row62_1,
row63_1
]

private def group64_1 : List RowInfo :=
[
row64_1,
row65_1,
row66_1,
row67_1,
row68_1,
row69_1,
row70_1,
row71_1
]

private def group72_1 : List RowInfo :=
[
row72_1,
row73_1,
row74_1,
row75_1,
row76_1,
row77_1,
row78_1,
row79_1
]

private def group80_1 : List RowInfo :=
[
row80_1,
row81_1,
row82_1,
row83_1,
row84_1,
row85_1,
row86_1,
row87_1
]

private def group88_1 : List RowInfo :=
[
row88_1,
row89_1,
row90_1,
row91_1,
row92_1,
row93_1,
row94_1,
row95_1
]

private def group96_1 : List RowInfo :=
[
row96_1,
row97_1,
row98_1,
row99_1,
row100_1,
row101_1,
row102_1,
row103_1
]

private def group104_1 : List RowInfo :=
[
row104_1,
row105_1,
row106_1,
row107_1,
row108_1,
row109_1,
row110_1,
row111_1
]

private def group112_1 : List RowInfo :=
[
row112_1,
row113_1,
row114_1,
row115_1,
row116_1,
row117_1,
row118_1,
row119_1
]

private def group120_1 : List RowInfo :=
[
row120_1
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem shape0 : shapeOK false data0 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem right0 : rightValid data0 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v0_0 : group0_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s0_0 : group0_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v8_0 : group8_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s8_0 : group8_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v16_0 : group16_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s16_0 : group16_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v24_0 : group24_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s24_0 : group24_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v32_0 : group32_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s32_0 : group32_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v40_0 : group40_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s40_0 : group40_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v48_0 : group48_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s48_0 : group48_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v56_0 : group56_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s56_0 : group56_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v64_0 : group64_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s64_0 : group64_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v72_0 : group72_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s72_0 : group72_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v80_0 : group80_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s80_0 : group80_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v88_0 : group88_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s88_0 : group88_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v96_0 : group96_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s96_0 : group96_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v104_0 : group104_0.all (rowValid data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s104_0 : group104_0.all (step1 false data0) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed0_0 : seedValid false data0 0 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed64_0 : seedValid false data0 64 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed128_0 : seedValid false data0 128 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed192_0 : seedValid false data0 192 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed256_0 : seedValid false data0 256 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed320_0 : seedValid false data0 320 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed384_0 : seedValid false data0 384 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed448_0 : seedValid false data0 448 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed512_0 : seedValid false data0 512 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed576_0 : seedValid false data0 576 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed640_0 : seedValid false data0 640 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed704_0 : seedValid false data0 704 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed768_0 : seedValid false data0 768 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed832_0 : seedValid false data0 832 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed896_0 : seedValid false data0 896 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed960_0 : seedValid false data0 960 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1024_0 : seedValid false data0 1024 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1088_0 : seedValid false data0 1088 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1152_0 : seedValid false data0 1152 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1216_0 : seedValid false data0 1216 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1280_0 : seedValid false data0 1280 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1344_0 : seedValid false data0 1344 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1408_0 : seedValid false data0 1408 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1472_0 : seedValid false data0 1472 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1536_0 : seedValid false data0 1536 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1600_0 : seedValid false data0 1600 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1664_0 : seedValid false data0 1664 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1728_0 : seedValid false data0 1728 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1792_0 : seedValid false data0 1792 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1856_0 : seedValid false data0 1856 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1920_0 : seedValid false data0 1920 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed1984_0 : seedValid false data0 1984 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2048_0 : seedValid false data0 2048 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2112_0 : seedValid false data0 2112 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2176_0 : seedValid false data0 2176 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2240_0 : seedValid false data0 2240 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2304_0 : seedValid false data0 2304 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2368_0 : seedValid false data0 2368 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2432_0 : seedValid false data0 2432 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2496_0 : seedValid false data0 2496 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed2560_0 : seedValid false data0 2560 1 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem shape1 : shapeOK true data1 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem right1 : rightValid data1 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v0_1 : group0_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s0_1 : group0_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v8_1 : group8_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s8_1 : group8_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v16_1 : group16_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s16_1 : group16_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v24_1 : group24_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s24_1 : group24_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v32_1 : group32_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s32_1 : group32_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v40_1 : group40_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s40_1 : group40_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v48_1 : group48_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s48_1 : group48_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v56_1 : group56_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s56_1 : group56_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v64_1 : group64_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s64_1 : group64_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v72_1 : group72_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s72_1 : group72_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v80_1 : group80_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s80_1 : group80_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v88_1 : group88_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s88_1 : group88_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v96_1 : group96_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s96_1 : group96_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v104_1 : group104_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s104_1 : group104_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v112_1 : group112_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s112_1 : group112_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v120_1 : group120_1.all (rowValid data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s120_1 : group120_1.all (step1 true data1) = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed0_1 : seedValid true data1 0 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed64_1 : seedValid true data1 64 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed128_1 : seedValid true data1 128 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed192_1 : seedValid true data1 192 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed256_1 : seedValid true data1 256 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed320_1 : seedValid true data1 320 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed384_1 : seedValid true data1 384 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed448_1 : seedValid true data1 448 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed512_1 : seedValid true data1 512 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed576_1 : seedValid true data1 576 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed640_1 : seedValid true data1 640 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed704_1 : seedValid true data1 704 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed768_1 : seedValid true data1 768 64 = true := by decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem seed832_1 : seedValid true data1 832 17 = true := by decide +kernel


private theorem checkedAppend {α : Type} (f : α → Bool) (a b : List α)
    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append,ha,hb]
  rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows0 : ∀ r ∈ data0.rs, rowValid data0 r = true := by
  have h : (((group0_0 ++ (group8_0 ++ group16_0)) ++ ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0))) ++ ((group56_0 ++ (group64_0 ++ group72_0)) ++ ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0)))).all (rowValid data0) = true := (checkedAppend (rowValid data0) ((group0_0 ++ (group8_0 ++ group16_0)) ++ ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0))) ((group56_0 ++ (group64_0 ++ group72_0)) ++ ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0))) (checkedAppend (rowValid data0) (group0_0 ++ (group8_0 ++ group16_0)) ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0)) (checkedAppend (rowValid data0) group0_0 (group8_0 ++ group16_0) v0_0 (checkedAppend (rowValid data0) group8_0 group16_0 v8_0 v16_0)) (checkedAppend (rowValid data0) (group24_0 ++ group32_0) (group40_0 ++ group48_0) (checkedAppend (rowValid data0) group24_0 group32_0 v24_0 v32_0) (checkedAppend (rowValid data0) group40_0 group48_0 v40_0 v48_0))) (checkedAppend (rowValid data0) (group56_0 ++ (group64_0 ++ group72_0)) ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0)) (checkedAppend (rowValid data0) group56_0 (group64_0 ++ group72_0) v56_0 (checkedAppend (rowValid data0) group64_0 group72_0 v64_0 v72_0)) (checkedAppend (rowValid data0) (group80_0 ++ group88_0) (group96_0 ++ group104_0) (checkedAppend (rowValid data0) group80_0 group88_0 v80_0 v88_0) (checkedAppend (rowValid data0) group96_0 group104_0 v96_0 v104_0))))
  exact List.all_eq_true.mp h

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps0 : ∀ r ∈ data0.rs, step1 false data0 r = true := by
  have h : (((group0_0 ++ (group8_0 ++ group16_0)) ++ ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0))) ++ ((group56_0 ++ (group64_0 ++ group72_0)) ++ ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0)))).all (step1 false data0) = true := (checkedAppend (step1 false data0) ((group0_0 ++ (group8_0 ++ group16_0)) ++ ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0))) ((group56_0 ++ (group64_0 ++ group72_0)) ++ ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0))) (checkedAppend (step1 false data0) (group0_0 ++ (group8_0 ++ group16_0)) ((group24_0 ++ group32_0) ++ (group40_0 ++ group48_0)) (checkedAppend (step1 false data0) group0_0 (group8_0 ++ group16_0) s0_0 (checkedAppend (step1 false data0) group8_0 group16_0 s8_0 s16_0)) (checkedAppend (step1 false data0) (group24_0 ++ group32_0) (group40_0 ++ group48_0) (checkedAppend (step1 false data0) group24_0 group32_0 s24_0 s32_0) (checkedAppend (step1 false data0) group40_0 group48_0 s40_0 s48_0))) (checkedAppend (step1 false data0) (group56_0 ++ (group64_0 ++ group72_0)) ((group80_0 ++ group88_0) ++ (group96_0 ++ group104_0)) (checkedAppend (step1 false data0) group56_0 (group64_0 ++ group72_0) s56_0 (checkedAppend (step1 false data0) group64_0 group72_0 s64_0 s72_0)) (checkedAppend (step1 false data0) (group80_0 ++ group88_0) (group96_0 ++ group104_0) (checkedAppend (step1 false data0) group80_0 group88_0 s80_0 s88_0) (checkedAppend (step1 false data0) group96_0 group104_0 s96_0 s104_0))))
  exact List.all_eq_true.mp h

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds0 : ∀ j < data0.num,
    coneOK false (data0.pcs.get j) = true ∧ checkedBans (data0.pcs.get j) = true :=
  @seed_sound false data0 (@seed_join false data0 0 1280 1281 (@seed_join false data0 0 640 640 (@seed_join false data0 0 320 320 (@seed_join false data0 0 128 192 (@seed_join false data0 0 64 64 seed0_0 seed64_0) (@seed_join false data0 128 64 128 seed128_0 (@seed_join false data0 192 64 64 seed192_0 seed256_0))) (@seed_join false data0 320 128 192 (@seed_join false data0 320 64 64 seed320_0 seed384_0) (@seed_join false data0 448 64 128 seed448_0 (@seed_join false data0 512 64 64 seed512_0 seed576_0)))) (@seed_join false data0 640 320 320 (@seed_join false data0 640 128 192 (@seed_join false data0 640 64 64 seed640_0 seed704_0) (@seed_join false data0 768 64 128 seed768_0 (@seed_join false data0 832 64 64 seed832_0 seed896_0))) (@seed_join false data0 960 128 192 (@seed_join false data0 960 64 64 seed960_0 seed1024_0) (@seed_join false data0 1088 64 128 seed1088_0 (@seed_join false data0 1152 64 64 seed1152_0 seed1216_0))))) (@seed_join false data0 1280 640 641 (@seed_join false data0 1280 320 320 (@seed_join false data0 1280 128 192 (@seed_join false data0 1280 64 64 seed1280_0 seed1344_0) (@seed_join false data0 1408 64 128 seed1408_0 (@seed_join false data0 1472 64 64 seed1472_0 seed1536_0))) (@seed_join false data0 1600 128 192 (@seed_join false data0 1600 64 64 seed1600_0 seed1664_0) (@seed_join false data0 1728 64 128 seed1728_0 (@seed_join false data0 1792 64 64 seed1792_0 seed1856_0)))) (@seed_join false data0 1920 320 321 (@seed_join false data0 1920 128 192 (@seed_join false data0 1920 64 64 seed1920_0 seed1984_0) (@seed_join false data0 2048 64 128 seed2048_0 (@seed_join false data0 2112 64 64 seed2112_0 seed2176_0))) (@seed_join false data0 2240 192 129 (@seed_join false data0 2240 64 128 seed2240_0 (@seed_join false data0 2304 64 64 seed2304_0 seed2368_0)) (@seed_join false data0 2432 64 65 seed2432_0 (@seed_join false data0 2496 64 1 seed2496_0 seed2560_0))))))

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem rows1 : ∀ r ∈ data1.rs, rowValid data1 r = true := by
  have h : ((((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ++ ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1))) ++ (((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ++ ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1)))).all (rowValid data1) = true := (checkedAppend (rowValid data1) (((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ++ ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1))) (((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ++ ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1))) (checkedAppend (rowValid data1) ((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1)) (checkedAppend (rowValid data1) (group0_1 ++ group8_1) (group16_1 ++ group24_1) (checkedAppend (rowValid data1) group0_1 group8_1 v0_1 v8_1) (checkedAppend (rowValid data1) group16_1 group24_1 v16_1 v24_1)) (checkedAppend (rowValid data1) (group32_1 ++ group40_1) (group48_1 ++ group56_1) (checkedAppend (rowValid data1) group32_1 group40_1 v32_1 v40_1) (checkedAppend (rowValid data1) group48_1 group56_1 v48_1 v56_1))) (checkedAppend (rowValid data1) ((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1)) (checkedAppend (rowValid data1) (group64_1 ++ group72_1) (group80_1 ++ group88_1) (checkedAppend (rowValid data1) group64_1 group72_1 v64_1 v72_1) (checkedAppend (rowValid data1) group80_1 group88_1 v80_1 v88_1)) (checkedAppend (rowValid data1) (group96_1 ++ group104_1) (group112_1 ++ group120_1) (checkedAppend (rowValid data1) group96_1 group104_1 v96_1 v104_1) (checkedAppend (rowValid data1) group112_1 group120_1 v112_1 v120_1))))
  exact List.all_eq_true.mp h

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem steps1 : ∀ r ∈ data1.rs, step1 true data1 r = true := by
  have h : ((((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ++ ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1))) ++ (((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ++ ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1)))).all (step1 true data1) = true := (checkedAppend (step1 true data1) (((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ++ ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1))) (((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ++ ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1))) (checkedAppend (step1 true data1) ((group0_1 ++ group8_1) ++ (group16_1 ++ group24_1)) ((group32_1 ++ group40_1) ++ (group48_1 ++ group56_1)) (checkedAppend (step1 true data1) (group0_1 ++ group8_1) (group16_1 ++ group24_1) (checkedAppend (step1 true data1) group0_1 group8_1 s0_1 s8_1) (checkedAppend (step1 true data1) group16_1 group24_1 s16_1 s24_1)) (checkedAppend (step1 true data1) (group32_1 ++ group40_1) (group48_1 ++ group56_1) (checkedAppend (step1 true data1) group32_1 group40_1 s32_1 s40_1) (checkedAppend (step1 true data1) group48_1 group56_1 s48_1 s56_1))) (checkedAppend (step1 true data1) ((group64_1 ++ group72_1) ++ (group80_1 ++ group88_1)) ((group96_1 ++ group104_1) ++ (group112_1 ++ group120_1)) (checkedAppend (step1 true data1) (group64_1 ++ group72_1) (group80_1 ++ group88_1) (checkedAppend (step1 true data1) group64_1 group72_1 s64_1 s72_1) (checkedAppend (step1 true data1) group80_1 group88_1 s80_1 s88_1)) (checkedAppend (step1 true data1) (group96_1 ++ group104_1) (group112_1 ++ group120_1) (checkedAppend (step1 true data1) group96_1 group104_1 s96_1 s104_1) (checkedAppend (step1 true data1) group112_1 group120_1 s112_1 s120_1))))
  exact List.all_eq_true.mp h

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
private theorem seeds1 : ∀ j < data1.num,
    coneOK true (data1.pcs.get j) = true ∧ checkedBans (data1.pcs.get j) = true :=
  @seed_sound true data1 (@seed_join true data1 0 448 401 (@seed_join true data1 0 192 256 (@seed_join true data1 0 64 128 seed0_1 (@seed_join true data1 64 64 64 seed64_1 seed128_1)) (@seed_join true data1 192 128 128 (@seed_join true data1 192 64 64 seed192_1 seed256_1) (@seed_join true data1 320 64 64 seed320_1 seed384_1))) (@seed_join true data1 448 192 209 (@seed_join true data1 448 64 128 seed448_1 (@seed_join true data1 512 64 64 seed512_1 seed576_1)) (@seed_join true data1 640 128 81 (@seed_join true data1 640 64 64 seed640_1 seed704_1) (@seed_join true data1 768 64 17 seed768_1 seed832_1))))

set_option maxRecDepth 32768 in
private theorem ordered0 : SortedRows data0 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem ordered1 : SortedRows data1 := by decide +kernel


set_option maxHeartbeats 8000000 in
private theorem finalProof :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  change ColorRange 17 18
  intro i hlo hhi label hv
  have h : i = 17 ∨ i = 18 := by omega
  rcases h with rfl | rfl
  · exact profile_sound false data0 shape0 ordered0 seeds0 rows0 right0 steps0 label hv
  · exact profile_sound true data1 shape1 ordered1 seeds1 rows1 right1 steps1 label hv


end E19TwoTriples

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 :=
  E19TwoTriples.finalProof
