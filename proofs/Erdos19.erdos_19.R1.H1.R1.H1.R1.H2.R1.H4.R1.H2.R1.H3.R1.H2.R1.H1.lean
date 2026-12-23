import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
The six outer profiles are enumerated by attaching frame points to their lines.
A checked permutation removes a branch only if it sends the current prefix to
a smaller one. The remaining assignments have packed eight-color certificates.
-/

namespace E19FourOuter
open Finset
open scoped Classical
open OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

open private outer frame cone base cross crossPairs Fits Proper encode12 decode12 count12
  encode12_lt encode12_decode12 decode12_encode12 encode12_injective encode12_inter count12_encode12
  testBit_encode12 clearBit clearBit_zero_iff encode12_eq_zero encode12_pair stateOf12 respects respects_outer respects_cone
  respects_frame map_keep_inter checkPerm perm_of_check moveMask moveMask_decode moveMask_bits pos
  pullback color_result checkColors pairwiseDisjoint disjoint_of_check missing Row Row.mk
  crossMasks pairMasks cross_mask cross_mem mask_free freePair outerLines attachFrame innerLines
  Valid SpaceValid valid_masks ColorRange from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev State := Finset Block

private def Good (S : State) : Prop :=
  ∃ R : Finset (Point × Point), R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
    ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c

private theorem free_iff {bs : List Nat} (hb : ∀ m ∈ bs, m < 4096) (P : Block) :
    freePair bs (encode12 P) = true ↔ ∀ A ∈ stateOf12 bs, ¬ P ⊆ A :=
  mask_free (row := Row.mk bs []) hb P

private theorem cross_repr :
    ∀ m ∈ crossMasks, ∃ x y : Point, x ∉ outer ∧ y ∈ outer ∧ encode12 {x,y} = m := by
  have h : crossMasks.all (fun m => decide (∃ x y : Point,
      x ∉ outer ∧ y ∈ outer ∧ encode12 {x,y} = m)) = true := by decide +kernel
  exact fun m hm => of_decide_eq_true (List.all_eq_true.mp h m hm)

private theorem base_repr : ∀ m ∈ ([15, 17, 18, 20, 24] : List Nat), decode12 m ∈ base := by
  have h : ([15, 17, 18, 20, 24] : List Nat).all (fun m => decide (decode12 m ∈ base)) = true := by
    decide +kernel
  exact fun m hm => of_decide_eq_true (List.all_eq_true.mp h m hm)

private theorem disjoint_check (ms : List Nat) (acc : Nat)
    (hp : ms.Pairwise (fun a b => a &&& b = 0))
    (ha : ∀ m ∈ ms, m &&& acc = 0) : pairwiseDisjoint ms acc = true := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp hp
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq]
    refine ⟨ha _ (by simp), ih _ ht (fun n hn => ?_)⟩
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.and_comm n m]
    exact ⟨hs _ hn, ha _ (List.mem_cons_of_mem _ hn)⟩

private theorem checker_complete {bs : List Nat} (hb : ∀ m ∈ bs, m < 4096)
    (hg : Good (stateOf12 bs)) : ∃ colors, checkColors bs colors = true := by
  classical
  obtain ⟨R, hR, hfit, c, hc⟩ := hg
  let T := base ∪ stateOf12 bs ∪ crossPairs R
  let colors : List (List Nat) := (List.finRange 8).map fun k =>
    (T.attach.toList.filter (fun A => c A == k)).map (fun A => encode12 A.val)
  have covered (A : Block) (hA : A ∈ T) : encode12 A ∈ colors.flatten := by
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_map_of_mem (List.mem_finRange (c ⟨A,hA⟩)), ?_⟩
    apply List.mem_map.mpr
    exact ⟨⟨A,hA⟩, List.mem_filter.mpr ⟨by simp, by simp⟩, rfl⟩
  refine ⟨colors, ?_⟩
  simp only [checkColors, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨by simp [colors], ?_⟩, ?_⟩, ?_⟩
  · intro ms hm
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    apply disjoint_check
    · rw [List.pairwise_map]
      apply ((T.attach.nodup_toList).filter _).pairwise_of_forall_ne
      intro A hA B hB hne
      rw [← encode12_inter, encode12_eq_zero]
      by_contra hn
      have hmeet : (A.val ∩ B.val).Nonempty := nonempty_iff_ne_empty.mpr hn
      exact hc A B hne hmeet ((beq_iff_eq.mp (List.mem_filter.mp hA).2).trans
        (beq_iff_eq.mp (List.mem_filter.mp hB).2).symm)
    · simp
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · have hmb : m < 4096 := by
        have b : ([15,17,18,20,24] : List Nat).all (· < 4096) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp b m h)
      rw [← encode12_decode12 hmb]
      exact covered _ (mem_union_left _ (mem_union_left _ (base_repr m h)))
    · rw [← encode12_decode12 (hb m h)]
      exact covered _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr h))))
  · intro i hi
    let v : Point := ⟨i, List.mem_range.mp hi⟩
    let G := cross (stateOf12 bs) \ R
    let L := (missing (Row.mk bs colors)).filter (fun m => m.testBit i)
    have hn : crossMasks.Nodup := by decide +kernel
    have hnd : L.Nodup := (hn.filter _).filter _
    have hp (m : Nat) (hm : m ∈ L) : ∃ p ∈ G, encode12 {p.1,p.2} = m ∧
        (p.1 = v ∨ p.2 = v) := by
      obtain ⟨hM, hv⟩ := List.mem_filter.mp hm
      obtain ⟨hmCross, hmFree⟩ := List.mem_filter.mp hM
      obtain ⟨hFree, hAbsent⟩ := Bool.and_eq_true_iff.mp hmFree
      obtain ⟨x,y,hx,hy,rfl⟩ := cross_repr m hmCross
      refine ⟨(x,y), mem_sdiff.mpr ⟨cross_mem.mpr ⟨hx,hy,(free_iff hb _).mp hFree⟩, ?_⟩, rfl, ?_⟩
      · intro hxy
        have hmT : ({x,y} : Block) ∈ T := mem_union_right _ (mem_image_of_mem _ hxy)
        change (!colors.flatten.contains (encode12 {x,y})) = true at hAbsent
        rw [List.contains_iff_mem.mpr (covered _ hmT)] at hAbsent
        contradiction
      · have hh := (testBit_encode12 {x,y} v).mp hv
        simpa [eq_comm] using hh
    have bound (f : Point × Point → Point) (hf : ∀ x y : Point, x ∉ outer → y ∈ outer →
        (x = v ∨ y = v) → f (x,y) = v)
        (h : (G.filter fun p => f p = v).card ≤ 4) : L.length ≤ 4 := by
      have hs : L.toFinset ⊆ (G.filter fun p => f p = v).image (fun p => encode12 {p.1,p.2}) := by
        intro m hm
        obtain ⟨⟨x,y⟩, hxy, eq, hh⟩ := hp m (List.mem_toFinset.mp hm)
        obtain ⟨hx,hy,_⟩ := cross_mem.mp (mem_sdiff.mp hxy).1
        exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨hxy,hf x y hx hy hh⟩, eq⟩
      rw [← List.toFinset_card_of_nodup hnd]
      exact (card_le_card hs).trans (card_image_le.trans h)
    by_cases hvo : v ∈ outer
    · exact bound Prod.snd (fun x y hx hy hh => hh.resolve_left (fun h => hx (h.symm ▸ hvo))) (hfit.2 v)
    · exact bound Prod.fst (fun x y hx hy hh => hh.resolve_right (fun h => hvo (h ▸ hy))) (hfit.1 v)


private theorem space_iff {bs : List Nat} (hb : ∀ m ∈ bs, m < 4096) :
    SpaceValid bs ↔ Valid bs := by
  refine ⟨valid_masks hb, ?_⟩
  intro h
  let M := bs.toFinset
  let big := M.filter fun a => 3 ≤ count12 a
  let S := stateOf12 bs
  have henc (m : Nat) (hm : m ∈ M) : encode12 (decode12 m) = m :=
    encode12_decode12 (hb m (List.mem_toFinset.mp hm))
  have hcard (m : Nat) (hm : m ∈ M) : (decode12 m).card = count12 m := by
    rw [← count12_encode12, henc m hm]
  have hinj : Set.InjOn decode12 (↑M : Set Nat) := by
    intro a ha b hb eq
    exact (henc a ha).symm.trans ((congrArg encode12 eq).trans (henc b hb))
  have hbig : big.image decode12 = S.filter (fun a => 3 ≤ a.card) := by
    ext A
    constructor
    · intro hA
      obtain ⟨m, hm', rfl⟩ := mem_image.mp hA
      obtain ⟨hm, hh⟩ := mem_filter.mp hm'
      exact mem_filter.mpr ⟨mem_image_of_mem _ hm, by rwa [hcard m hm]⟩
    · intro hA
      obtain ⟨hA, hh⟩ := mem_filter.mp hA
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,by rwa [← hcard m hm]⟩,rfl⟩
  have hbc : (big.image decode12).card = big.card :=
    card_image_of_injOn (hinj.mono fun _ (hm : _ ∈ big) => (mem_filter.mp hm).1)
  rw [hbig] at hbc
  obtain ⟨hs,hl,hn,hx,hcov,hcost⟩ := h
  change (∀ A ∈ S, A.card ≤ 4) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, by rwa [hbc], by rwa [hbc], ?_, ?_⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    rw [hcard a ha]
    exact hs a ha
  · intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    rw [← count12_encode12, encode12_inter, henc a ha, henc b hb]
    exact hl a ha b hb (fun eq => hne (congrArg decode12 eq))
  · intro x hx
    have hx5 : 5 ≤ x.val := by simpa [outer] using hx
    obtain ⟨m, hm, ht⟩ := hcov x.val (List.mem_toFinset.mpr
      (List.mem_range'_1.mpr ⟨hx5, x.isLt⟩))
    have hm' := mem_filter.mp hm
    refine ⟨decode12 m, mem_image_of_mem _ hm'.1, ?_, ?_⟩
    · rw [hcard m hm'.1]; exact hm'.2
    · exact mem_filter.mpr ⟨mem_univ _, ht⟩
  · change (∑ A ∈ M.image decode12, (A.card.choose 2 - 1)) ≤ 25
    rw [sum_image (fun _ ha _ hb => hinj ha hb)]
    have heq : (∑ m ∈ M, ((decode12 m).card.choose 2 - 1)) =
        ∑ m ∈ M, ((count12 m).choose 2 - 1) := sum_congr rfl (fun m hm => by rw [hcard m hm])
    rw [heq]
    exact hcost

private theorem reverse_respects {e : Point ≃ Point} (he : respects e) : respects e.symm := by
  intro x
  simpa using (he (e.symm x)).symm

private theorem image_space_valid {bs cs : List Nat} {e : Point ≃ Point} (he : respects e)
    (hstate : stateOf12 cs = (stateOf12 bs).image (map e.toEmbedding))
    (hv : SpaceValid bs) : SpaceValid cs := by
  let S := stateOf12 bs
  let T := stateOf12 cs
  obtain ⟨hs,hl,hn,hx,hcov,hcost⟩ := hv
  change (∀ A ∈ T, A.card ≤ 4) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hcount : (T.filter fun A => 3 ≤ A.card).card =
      (S.filter fun A => 3 ≤ A.card).card := by
    rw [show (T.filter fun A => 3 ≤ A.card) =
        (S.filter fun A => 3 ≤ A.card).image (map e.toEmbedding) from by
      rw [show T = S.image (map e.toEmbedding) from hstate]
      ext A
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨⟨B,hB,rfl⟩,hh⟩
        exact ⟨B,⟨hB,by simpa using hh⟩,rfl⟩
      · rintro ⟨B,⟨hB,hh⟩,rfl⟩
        exact ⟨⟨B,hB,rfl⟩,by simpa using hh⟩]
    exact card_image_of_injective _ (map_injective _)
  refine ⟨?_, ?_, by rwa [hcount], by rwa [hcount], ?_, ?_⟩
  · intro A hA
    change A ∈ stateOf12 cs at hA
    rw [hstate] at hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    simpa using hs B hB
  · intro A hA B hB hne
    change A ∈ stateOf12 cs at hA
    rw [hstate] at hA hB
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    rw [← map_inter,card_map]
    exact hl U hU V hV (fun eq => hne (congrArg _ eq))
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨A,hA,hAc,hy⟩ := hcov y ((respects_outer he y).mp hx)
    exact ⟨A.map e.toEmbedding, hstate.symm ▸ mem_image_of_mem _ hA,
      by simpa using hAc, mem_map.mpr ⟨y,hy,rfl⟩⟩
  · change (∑ A ∈ T, (A.card.choose 2 - 1)) ≤ 25
    rw [show T = S.image (map e.toEmbedding) from hstate, sum_image (fun _ _ _ _ h => map_injective _ h)]
    simpa using hcost

private def attach (m : Nat) (d : Fin 5) : Nat :=
  attachFrame m (if d = 0 then 4 else ⟨d.val - 1, by omega⟩)

private def digits (ls : List Nat) (f : Nat → Fin 5) : List (Fin 5) := ls.map f
private def blocks (ls : List Nat) (f : Nat → Fin 5) : List Nat := ls.map fun m => attach m (f m)

private def profileOK (ls : List Nat) : Bool :=
  decide ls.Nodup && ls.all fun m => (m &&& 4064) == m &&
    (List.finRange 5).all fun d =>
      (attach m d &&& 4064) == m && decide (attach m d < 4096)

private theorem profile_attach {ls : List Nat} (h : profileOK ls = true)
    {m : Nat} (hm : m ∈ ls) (d : Fin 5) :
    attach m d &&& 4064 = m ∧ attach m d < 4096 := by
  simp only [profileOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h.2 m hm).2 d (List.mem_finRange d)

private theorem blocks_bound {ls : List Nat} (h : profileOK ls = true) (f : Nat → Fin 5) :
    ∀ a ∈ blocks ls f, a < 4096 := by
  intro a ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  exact (profile_attach h hm _).2

private theorem blocks_nodup {ls : List Nat} (h : profileOK ls = true) (f : Nat → Fin 5) :
    (blocks ls f).Nodup := by
  apply (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).map_on
  intro a ha b hb he
  have h' := congrArg (fun x => x &&& 4064) he
  simpa only [profile_attach h ha, profile_attach h hb] using h'

private structure Rule where
  word : Nat
  indices : List Nat

private def atIndex (ls : List Nat) (r : Rule) (j : Nat) : Nat := ls[r.indices[j]?.getD 0]?.getD 0

private def ruleOK (ls : List Nat) (r : Rule) : Bool :=
  checkPerm r.word &&
  decide (r.indices.Perm (List.range ls.length)) &&
  (List.range ls.length).all fun j =>
    (List.finRange 5).all fun d =>
      moveMask r.word (attach (ls[j]?.getD 0) d) == attach (atIndex ls r j) d

private def frameOrder (ds : List (Fin 5)) : List (Fin 5) :=
  (ds.filter (· != 0) ++ [1,2,3,4]).eraseDups

private def rename (ord : List (Fin 5)) (d : Fin 5) : Fin 5 :=
  if d = 0 then 0 else ⟨ord.idxOf d % 4 + 1, by omega⟩

private def frameWord (ord : List (Fin 5)) : Nat :=
  ((ord.map fun (x : Fin 5) => x.val - 1) ++ [4,5,6,7,8,9,10,11]).foldr (fun x w => x ||| (w <<< 4)) 0

private def frameOK (ls : List Nat) : Bool :=
  ([1,2,3,4] : List (Fin 5)).permutations'.all fun ord =>
    checkPerm (frameWord ord) && ls.all fun m =>
      (List.finRange 5).all fun d =>
        moveMask (frameWord ord) (attach m (rename ord d)) == attach m d

private theorem erase_nodup (ds : List (Fin 5)) : ds.eraseDups.Nodup := by
  match ds with
  | [] => simp
  | d :: ds =>
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
    exact ⟨by simp, erase_nodup _⟩
termination_by ds.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem frameOrder_perm (ds : List (Fin 5)) :
    (frameOrder ds).Perm [1,2,3,4] := by
  apply List.perm_of_nodup_nodup_toFinset_eq (erase_nodup _) (by decide)
  ext d
  simp only [List.mem_toFinset, List.mem_eraseDups, List.mem_append]
  fin_cases d <;> simp

private theorem state_of_move {src dst : List Nat} {w : Nat} {e : Point ≃ Point}
    (he : ∀ j, (e j).val = pos w j.val)
    (hh : ∀ m, m ∈ dst ↔ ∃ b ∈ src, moveMask w b = m) :
    stateOf12 dst = (stateOf12 src).image (map e.toEmbedding) := by
  ext A
  simp only [stateOf12, mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨b,hb,rfl⟩ := (hh m).mp hm
    exact ⟨decode12 b, ⟨b,hb,rfl⟩, (moveMask_decode he _).symm⟩
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨moveMask w b, (hh _).mpr ⟨b,hb,rfl⟩, moveMask_decode he _⟩

private theorem transform_frame {ls : List Nat} (hf : frameOK ls = true)
    (ds : List (Fin 5)) (f : Nat → Fin 5) :
    ∃ e : Point ≃ Point, respects e ∧
      stateOf12 (blocks ls f) =
        (stateOf12 (blocks ls (fun m => rename (frameOrder ds) (f m)))).image (map e.toEmbedding) := by
  let o := frameOrder ds
  have hp : o ∈ ([1,2,3,4] : List (Fin 5)).permutations' :=
    List.mem_permutations'.mpr (frameOrder_perm ds)
  have ho := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hf o hp)
  obtain ⟨e, he, hpos⟩ := perm_of_check ho.1
  refine ⟨e, he, state_of_move hpos ?_⟩
  intro m
  simp only [blocks, List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hh := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ho.2 a ha)
      (f a) (List.mem_finRange _))
    exact ⟨_,⟨a,ha,rfl⟩,hh⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    have hh := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ho.2 a ha)
      (f a) (List.mem_finRange _))
    exact ⟨a,ha,hh.symm⟩

private def pull (ls : List Nat) (r : Rule) (f : Nat → Fin 5) (m : Nat) : Fin 5 :=
  f (atIndex ls r (ls.idxOf m))

private theorem transform_outer {ls : List Nat} (hn : ls.Nodup) {r : Rule} (hr : ruleOK ls r = true)
    (f : Nat → Fin 5) :
    ∃ e : Point ≃ Point, respects e ∧
      stateOf12 (blocks ls f) =
        (stateOf12 (blocks ls (pull ls r f))).image (map e.toEmbedding) := by
  simp only [ruleOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hr
  obtain ⟨e, he, hpos⟩ := perm_of_check hr.1.1
  refine ⟨e, he, state_of_move hpos ?_⟩
  intro b
  simp only [blocks, List.mem_map]
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hm
    have hk' : k ∈ r.indices := hr.1.2.mem_iff.mpr (List.mem_range.mpr hk)
    obtain ⟨j,hj,hkj⟩ := List.mem_iff_getElem.mp hk'
    have hj' : j < ls.length := by rw [← List.length_range (n := ls.length), ← hr.1.2.length_eq]; exact hj
    have ha := List.getElem_mem (l := ls) hj'
    refine ⟨_,⟨ls[j],ha,rfl⟩,?_⟩
    have hjj : ls.idxOf ls[j] = j := List.Nodup.idxOf_getElem hn _ (by assumption)
    have hat : atIndex ls r j = ls[k] := by simp only [atIndex, List.getElem?_eq_getElem hj, Option.getD_some, hkj, List.getElem?_eq_getElem hk]
    simpa only [pull, hjj, hat, List.getElem?_eq_getElem hj', Option.getD_some] using
      hr.2 j hj' (f ls[k]) (List.mem_finRange _)
  · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hm
    have hjj : ls.idxOf ls[j] = j := List.Nodup.idxOf_getElem hn _ (by assumption)
    have hj' : j < r.indices.length := by rw [hr.1.2.length_eq]; simpa using hj
    have hk : r.indices[j] < ls.length :=
      List.mem_range.mp (hr.1.2.mem_iff.mp (List.getElem_mem hj'))
    refine ⟨ls[r.indices[j]], List.getElem_mem hk, ?_⟩
    have hat : atIndex ls r j = ls[r.indices[j]] := by simp [atIndex, hj', hk]
    simpa only [pull, hjj, hat, List.getElem?_eq_getElem hj, Option.getD_some] using
      (hr.2 j hj (f ls[r.indices[j]]) (List.mem_finRange _)).symm


private def key (ds : List (Fin 5)) : Nat := ds.foldl (fun n x => 8 * n + x.val) 0

private theorem fold_key (ds : List (Fin 5)) (n : Nat) :
    ds.foldl (fun n x => 8 * n + x.val) n = 8 ^ ds.length * n + key ds := by
  induction ds generalizing n with
  | nil => simp [key]
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons, key] at *
    rw [ih (8*n+d.val), ih (8*0+d.val), pow_succ]
    ring

private theorem key_append (xs ys : List (Fin 5)) :
    key (xs ++ ys) = 8 ^ ys.length * key xs + key ys := by
  simp only [key, List.foldl_append]
  exact fold_key ys _

private theorem key_bound (ds : List (Fin 5)) : key ds < 8 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => decide
  | append_singleton xs d ih =>
    rw [key_append, List.length_append, List.length_singleton, pow_succ]
    have hd := d.isLt
    have kd : key [d] = d.val := by simp [key]
    rw [pow_zero, one_mul, kd, pow_succ]
    omega

private theorem key_prefix_lt {xs ys : List (Fin 5)} (hlen : xs.length = ys.length)
    {n : Nat} (h : key (xs.take n) < key (ys.take n)) : key xs < key ys := by
  rw [← List.take_append_drop n xs, ← List.take_append_drop n ys]
  rw [key_append, key_append]
  have eq : (xs.drop n).length = (ys.drop n).length := by simp [hlen]
  rw [← eq]
  have hk := key_bound (xs.drop n)
  have hstep := Nat.mul_le_mul_left (8 ^ (xs.drop n).length) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hstep
  omega

private def permPrefix (pre : List (Fin 5)) (r : Rule) : List (Fin 5) :=
  (r.indices.take pre.length).map (fun k => pre[k]?.getD 0)

private def canonical (ds : List (Fin 5)) : List (Fin 5) := ds.map (rename (frameOrder ds))

/-- Compare the relabeled prefix one digit at a time. The checked comparison
below also verifies the candidate permutation before pruning a branch. -/
private def seemsLess (seen : List (Fin 5)) : List (Fin 5) → List (Fin 5) → Bool
  | a :: as, b :: bs =>
    let k := seen.idxOf a
    let d := if a == 0 then 0 else k+1
    if d < b.val then true else
    if d == b.val then
      seemsLess (if a != 0 && k == seen.length then seen ++ [a] else seen) as bs
    else false
  | _, _ => false

private def better (rs : List Rule) (pre : List (Fin 5)) : Bool :=
  (seemsLess [] pre pre && (key (canonical pre) < key pre)) ||
  rs.any (fun r =>
    seemsLess [] (permPrefix pre r) pre &&
    (((r.indices.take pre.length).all (· < pre.length)) &&
      (key (canonical (permPrefix pre r)) < key pre)))

private def Bad (ls : List Nat) (f : Nat → Fin 5) : Prop :=
  SpaceValid (blocks ls f) ∧ ¬ Good (stateOf12 (blocks ls f))

private theorem bad_pull {ls : List Nat} {f g : Nat → Fin 5} (h : Bad ls f)
    {e : Point ≃ Point} (he : respects e)
    (heq : stateOf12 (blocks ls f) = (stateOf12 (blocks ls g)).image (map e.toEmbedding)) :
    Bad ls g := by
  have rev : stateOf12 (blocks ls g) =
      (stateOf12 (blocks ls f)).image (map e.symm.toEmbedding) := by
    rw [heq, image_image]
    have hcomp : map e.symm.toEmbedding ∘ map e.toEmbedding = id := by
      funext A
      simp [Finset.map_map]
    rw [hcomp, image_id]
  refine ⟨image_space_valid (reverse_respects he) rev h.1, ?_⟩
  intro hg
  apply h.2
  exact pullback (reverse_respects he) _ (rev.symm ▸ hg)

private theorem permPrefix_eq {ls : List Nat} (hn : ls.Nodup) {r : Rule}
    (hr : ruleOK ls r = true) (f : Nat → Fin 5) (n : Nat)
    (hvalid : ((r.indices.take ((digits ls f).take n).length).all
      (· < ((digits ls f).take n).length)) = true) :
    permPrefix ((digits ls f).take n) r = (digits ls (pull ls r f)).take n := by
  have hp : r.indices.Perm (List.range ls.length) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).2
  have hlength : r.indices.length = ls.length := by simpa using hp.length_eq
  apply List.ext_getElem
  · simp [permPrefix, digits, hlength]
  · intro j hj hk
    simp only [permPrefix, digits, List.length_take, List.length_map] at hj
    have hj' : j < (r.indices.take (min n ls.length)).length := by simpa using hj
    have hjls : j < ls.length := by omega
    have hjr : j < r.indices.length := by omega
    have hget : (r.indices.take (min n ls.length))[j] = r.indices[j] := by simp
    have ht := of_decide_eq_true (List.all_eq_true.mp hvalid
        ((r.indices.take (min n ls.length))[j]) (by
          simpa [digits] using List.getElem_mem hj'))
    simp only [digits, List.length_take, List.length_map, hget] at ht
    have htt : r.indices[j] < ((ls.map f).take n).length := by simpa using ht
    have htls : r.indices[j] < ls.length := by omega
    simp only [permPrefix, digits, List.length_take, List.length_map, List.getElem_map, List.getElem_take]
    rw [List.getElem?_eq_getElem htt, Option.getD_some, List.getElem_take, List.getElem_map]
    have hi : ls.idxOf ls[j] = j := hn.idxOf_getElem j hjls
    simp only [pull, atIndex, hi, List.getElem?_eq_getElem hjr, List.getElem?_eq_getElem htls,
      Option.getD_some]

private theorem no_better {ls : List Nat} (hn : ls.Nodup) (hf : frameOK ls = true)
    {rs : List Rule} (hr : ∀ r ∈ rs, ruleOK ls r = true)
    {f : Nat → Fin 5} (hb : Bad ls f)
    (hmin : ∀ g, Bad ls g → key (digits ls f) ≤ key (digits ls g))
    (n : Nat) : better rs ((digits ls f).take n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [better, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  let ds := (digits ls f).take n
  have use_frame (g : Nat → Fin 5) (hg : Bad ls g)
      (hk : key (canonical ((digits ls g).take n)) < key ds) : False := by
    let o := frameOrder ((digits ls g).take n)
    let gg := fun m => rename o (g m)
    obtain ⟨e,he,heq⟩ := transform_frame hf ((digits ls g).take n) g
    have hg' : Bad ls gg := bad_pull hg he heq
    apply (Nat.not_lt_of_ge (hmin gg hg'))
    apply key_prefix_lt (n := n) (by simp [digits])
    have heq' : (digits ls gg).take n = canonical ((digits ls g).take n) := by
      simp [gg, o, canonical, digits, List.map_take, List.map_map, Function.comp_def]
    rwa [heq']
  rcases h with h | ⟨r,hr',_,hs,h⟩
  · exact use_frame f hb h.2
  · obtain ⟨e,he,heq⟩ := transform_outer hn (hr r hr') f
    exact use_frame (pull ls r f) (bad_pull hb he heq)
      (by rwa [← permPrefix_eq hn (hr r hr') f n hs])

private structure Seed where
  pre : List (Fin 5)
  rem : List Nat
  masks : List Nat
  cost : Nat
  big : Nat
  support : Nat
  deriving Inhabited, DecidableEq

private def validNext (s : Seed) (b : Nat) : Bool :=
  (count12 b ≤ 4) &&
  s.masks.all (fun a => clearBit (a &&& b) == 0) &&
  s.cost + ((count12 b).choose 2 - 1) ≤ 25

private def extend (s : Seed) (m : Nat) (ms : List Nat) (d : Fin 5) : Seed :=
  let b := attach m d
  let n := count12 b
  ⟨s.pre ++ [d], ms, b :: s.masks, s.cost + (n.choose 2 - 1),
    s.big + (if 3 ≤ n then 1 else 0), s.support ||| (if 3 ≤ n then b &&& 4064 else 0)⟩

private abbrev SplitRules := List (List Rule)

private def viable (rs : SplitRules) (s : Seed) : Bool :=
  !better (rs[s.pre.length]?.getD []) s.pre

private def walk (rs : SplitRules) : Nat → Seed → List Seed
  | 0, s => if viable rs s then [s] else []
  | fuel+1, s =>
    if viable rs s then
      match s.rem with
      | [] => if s.big ≥ 4 && s.support == 4064 then [s] else []
      | m :: ms => (List.finRange 5).flatMap fun d =>
          if validNext s (attach m d) then walk rs fuel (extend s m ms d) else []
    else []

private def root (ls : List Nat) : Seed := ⟨[],ls,[],0,0,0⟩

private def agrees (ls : List Nat) (f : Nat → Fin 5) (s : Seed) : Prop :=
  let n := s.pre.length
  s.rem = ls.drop n ∧ s.pre = (digits ls f).take n ∧
  s.masks = ((blocks ls f).take n).reverse ∧
  s.cost = (s.masks.map (fun m => (count12 m).choose 2 - 1)).sum ∧
  s.big = (s.masks.filter (fun m => 3 ≤ count12 m)).length ∧
  s.support = (s.masks.filter (fun m => 3 ≤ count12 m)).foldr (fun m a => (m &&& 4064) ||| a) 0

private theorem extend_agrees {ls : List Nat} {f : Nat → Fin 5} {s : Seed} {m : Nat}
    {ms : List Nat} (hm : agrees ls f s) (hs : s.rem = m :: ms) :
    agrees ls f (extend s m ms (f m)) := by
  obtain ⟨hrem,hpre,hmask,hcost,hbig,hsup⟩ := hm
  have hd : ls.drop s.pre.length = m :: ms := hrem.symm.trans hs
  have hi : s.pre.length < ls.length := by
    have := congrArg List.length hd
    simp at this
    omega
  have hget : ls[s.pre.length] = m := by
    have := congrArg List.head? hd
    simpa [List.head?_drop, hi] using this
  have hd' : ls.drop (s.pre.length+1) = ms := by
    have hh := congrArg (List.drop 1) hd
    simpa [List.drop_drop, Nat.add_comm] using hh
  have ht (g : Nat → Nat) : (ls.map g).take (s.pre.length+1) =
      (ls.map g).take s.pre.length ++ [g m] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp [hget]
  have ht' : (digits ls f).take (s.pre.length+1) = s.pre ++ [f m] := by
    rw [digits, List.take_succ_eq_append_getElem (by simpa using hi)]
    rw [List.getElem_map, hget]
    exact congrArg (· ++ [f m]) hpre.symm
  have hms : ((blocks ls f).take (s.pre.length+1)).reverse = attach m (f m) :: s.masks := by
    rw [blocks, ht, List.reverse_append, List.reverse_singleton, ← blocks, ← hmask]
    rfl
  have sz : (s.pre ++ [f m]).length = s.pre.length+1 := by simp
  simp only [agrees, extend, sz, hd', ht', hms, true_and, List.map_cons, List.sum_cons]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hbig]
    by_cases hh : 3 ≤ count12 (attach m (f m)) <;>
      simp [hh, Nat.add_comm]
  · rw [hsup]
    by_cases hh : 3 ≤ count12 (attach m (f m)) <;>
      simp [hh, Nat.or_comm]

private theorem support_bit (ms : List Nat) (j : Nat) :
    ((ms.foldr (fun m a => (m &&& 4064) ||| a) 0) : Nat).testBit j = true ↔
      (4064 : Nat).testBit j = true ∧ ∃ m ∈ ms, m.testBit j = true := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true,
      ih, List.mem_cons]
    aesop

private theorem complete_leaf {ls : List Nat} {f : Nat → Fin 5} {s : Seed}
    (hn : (blocks ls f).Nodup) (hv : Valid (blocks ls f))
    (hm : agrees ls f s) (hs : s.rem = []) :
    s.big ≥ 4 ∧ s.support = 4064 ∧ s.masks = (blocks ls f).reverse := by
  obtain ⟨hrem,hpre,hmask,hcost,hbig,hsup⟩ := hm
  have hl : ls.length ≤ s.pre.length := List.drop_eq_nil_iff.mp (hrem.symm.trans hs)
  rw [List.take_of_length_le (by simpa [blocks] using hl)] at hmask
  have L : s.masks.Nodup := hmask.symm ▸ List.nodup_reverse.mpr hn
  have hset : s.masks.toFinset = (blocks ls f).toFinset := by simp [hmask]
  have big_eq : (s.masks.filter fun m => 3 ≤ count12 m).toFinset =
      (blocks ls f).toFinset.filter (fun m => 3 ≤ count12 m) := by
    ext m; simp [← hset]
  obtain ⟨_,_,h4,_,hc,_⟩ := hv
  refine ⟨?_, ?_, hmask⟩
  · rw [hbig, ← List.toFinset_card_of_nodup (L.filter _), big_eq]
    exact h4
  · rw [hsup]
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [support_bit]
    refine ⟨And.left, fun hj => ⟨hj, ?_⟩⟩
    have hr : j ∈ List.range' 5 7 := by
      have hlt : j < 12 := by
        by_contra! hh
        have hz := Nat.testBit_lt_two_pow (show 4064 < 2^j from
          (by decide : 4064 < 2^12).trans_le (Nat.pow_le_pow_right (by decide) hh))
        simp [hz] at hj
      have hcheck : (List.range 12).all (fun k =>
          decide ((4064 : Nat).testBit k = true → k ∈ List.range' 5 7)) = true := by decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp hcheck _ (List.mem_range.mpr hlt))) hj
    obtain ⟨m,hm,ht⟩ := hc j (List.mem_toFinset.mpr hr)
    exact ⟨m,List.mem_toFinset.mp (big_eq.symm ▸ hm),ht⟩

private theorem next_ok {ls : List Nat} {f : Nat → Fin 5} {s : Seed} {m : Nat} {ms : List Nat}
    (hn : (blocks ls f).Nodup) (hv : Valid (blocks ls f))
    (hm : agrees ls f s) (hs : s.rem = m :: ms) : validNext s (attach m (f m)) = true := by
  have hm' := extend_agrees hm hs
  obtain ⟨_,_,hmask,hcost,_,_⟩ := hm'
  change attach m (f m) :: s.masks = _ at hmask
  have nd : (attach m (f m) :: s.masks).Nodup := by
    rw [hmask]
    exact List.nodup_reverse.mpr (hn.sublist (List.take_sublist _ _))
  have sub : ∀ a ∈ attach m (f m) :: s.masks, a ∈ (blocks ls f).toFinset := by
    intro a ha
    apply List.mem_toFinset.mpr
    exact (List.take_sublist _ _).subset (List.mem_reverse.mp (hmask ▸ ha))
  obtain ⟨hsize,hlin,_,_,_,hbudget⟩ := hv
  simp only [validNext, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, clearBit_zero_iff]
  refine ⟨⟨hsize _ (sub _ (by simp)), ?_⟩, ?_⟩
  · intro a ha
    have hne : a ≠ attach m (f m) := by
      intro h
      exact (List.nodup_cons.mp nd).1 (h ▸ ha)
    exact hlin _ (sub _ (by simp [ha])) _ (sub _ (by simp)) hne
  · change (extend s m ms (f m)).cost ≤ 25
    rw [hcost]
    change ((attach m (f m) :: s.masks).map (fun m => (count12 m).choose 2 - 1)).sum ≤ 25
    rw [← List.sum_toFinset _ nd]
    exact (sum_le_sum_of_subset (fun _ hh => sub _ (List.mem_toFinset.mp hh))).trans hbudget

private theorem walk_covers {ls : List Nat} {f : Nat → Fin 5} {rs : SplitRules}
    (hn : ls.Nodup) (hnd : (blocks ls f).Nodup) (hv : Valid (blocks ls f)) (hf : frameOK ls = true)
    (hr : ∀ rr ∈ rs, ∀ r ∈ rr, ruleOK ls r = true) (hb : Bad ls f)
    (hmin : ∀ g, Bad ls g → key (digits ls f) ≤ key (digits ls g))
    (k : Nat) (s : Seed) (hm : agrees ls f s) :
    ∃ t ∈ walk rs k s, agrees ls f t ∧ (t.rem = [] ∨ t.rem.length + k = s.rem.length) := by
  have no (s : Seed) (hm : agrees ls f s) : viable rs s = true := by
    unfold viable
    rw [hm.2.1]
    rw [Bool.not_eq_true_eq_eq_false]
    apply no_better hn hf _ hb hmin
    cases hx : rs[((digits ls f).take s.pre.length).length]? with
    | none => simp
    | some rr =>
      simpa [hx] using hr rr (List.mem_of_getElem? hx)
  induction k generalizing s with
  | zero => exact ⟨s,by simp [walk, no s hm],hm,Or.inr (by simp)⟩
  | succ k ih =>
    cases hs : s.rem with
    | nil =>
      obtain ⟨h1,h2,_⟩ := complete_leaf hnd hv hm hs
      exact ⟨s,by simp [walk,no s hm,hs,h1,h2],hm,Or.inl hs⟩
    | cons m ms =>
      obtain ⟨t,ht,hmt,hlen⟩ := ih _ (extend_agrees hm hs)
      refine ⟨t, ?_, hmt, ?_⟩
      · simp only [walk,no s hm,if_true,hs,List.mem_flatMap]
        exact ⟨f m,List.mem_finRange _,by simpa [next_ok hnd hv hm hs] using ht⟩
      · rcases hlen with h | h
        · exact Or.inl h
        · right
          change t.rem.length + k = ms.length at h
          change t.rem.length + (k+1) = ms.length+1
          omega

private def neighbors (i : Nat) : List Nat :=
  if i < 5 then List.range' 5 7 else List.range 5

private def incidentMask (bs : List Nat) (i : Nat) : Nat :=
  bs.foldr (fun b acc => if b.testBit i then b ||| acc else acc) 0

private theorem incident_bit (bs : List Nat) (i j : Nat) :
    (incidentMask bs i).testBit j = true ↔
      ∃ b ∈ bs, b.testBit i = true ∧ b.testBit j = true := by
  induction bs with
  | nil => simp [incidentMask]
  | cons b bs ih =>
    rw [show incidentMask (b :: bs) i =
      if b.testBit i then b ||| incidentMask bs i else incidentMask bs i from rfl]
    by_cases h : b.testBit i = true
    · simp only [h, if_true, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
      aesop
    · -- No contribution from a block that avoids the fixed point.
      have hb : b.testBit i = false := Bool.eq_false_iff.mpr h
      simp only [hb, Bool.false_eq_true, if_false, ih, List.mem_cons]
      aesop

private def pairMask (i j : Nat) : Nat := (1 <<< i) ||| (1 <<< j)

private theorem neighbor_pairs (i : Nat) (hi : i < 12) :
    (crossMasks.filter (fun m => m.testBit i)).Perm ((neighbors i).map (pairMask i)) := by
  have h : (List.range 12).all (fun i => decide
      ((crossMasks.filter (fun m => m.testBit i)).Perm ((neighbors i).map (pairMask i)))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hi))

private theorem pair_le_bits {b i j : Nat}
    (hi : b.testBit i = true) (hj : b.testBit j = true) : b &&& pairMask i j = pairMask i j := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, pairMask, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow]
  by_cases hk : i = k
  · subst k
    simp [hi]
  · by_cases hk' : j = k
    · subst k
      simp [hj, hk]
    · simp [hk,hk']

private def withNat {α : Type} (f : Nat → α) : Nat → α
  | 0 => f 0
  | n+1 => f (n+1)

private theorem withNat_eq {α : Type} (f : Nat → α) (n : Nat) :
    withNat f n = f n := by cases n <;> rfl

private def enough (bs extras : List Nat) : Bool :=
  (List.range 12).all fun i =>
    withNat (fun hits => decide (((neighbors i).filter fun j => !hits.testBit j).length ≤ 4))
      (incidentMask (bs ++ extras) i)

private theorem neighbors_valid {i j : Nat} (_hi : i ∈ List.range 12) (hj : j ∈ neighbors i) :
    j < 12 ∧ i ≠ j := by
  unfold neighbors at hj
  split at hj
  · have := List.mem_range'_1.mp hj
    omega
  · have := List.mem_range.mp hj
    omega

private theorem cross_info (b : Nat) (hb : b ∈ crossMasks) :
    b < 4096 ∧ (decode12 b).card = 2 := by
  have h : crossMasks.all (fun m => decide (m < 4096 ∧ (decode12 m).card = 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

private theorem filter_length_le (l : List Nat) (p q : Nat → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a
    · cases hq : q a <;> simp [hp,hq] <;> omega
    · have hq := h a (by simp) hp
      simpa [hp,hq] using hl

private theorem fast_color_sound {bs extras : List Nat} {colors : List (List Nat)}
    (hextra : ∀ m ∈ extras, m ∈ crossMasks ∧ m ∈ colors.flatten)
    (hlen : (colors.length == 8) = true)
    (hdisj : colors.all (fun ms => pairwiseDisjoint ms 0) = true)
    (hcover : ([15,17,18,20,24] ++ bs).all colors.flatten.contains = true)
    (henough : enough bs extras = true) : checkColors bs colors = true := by
  simp only [checkColors, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hlen, List.all_eq_true.mp hdisj⟩, List.all_eq_true.mp hcover⟩, ?_⟩
  intro i hi
  simp only [enough, withNat_eq] at henough
  have h := of_decide_eq_true (List.all_eq_true.mp henough i hi)
  let q (p : Nat) := freePair bs p && !colors.flatten.contains p
  let r (j : Nat) := !(incidentMask (bs ++ extras) i).testBit j
  have hs (j : Nat) (hj : j ∈ neighbors i) (hq : q (pairMask i j) = true) : r j = true := by
    unfold r
    rw [Bool.not_eq_true_eq_eq_false]
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨b,hb,hbi,hbj⟩ := (incident_bit _ _ _).mp hh
    obtain ⟨hfree,habsent⟩ := Bool.and_eq_true_iff.mp hq
    rcases List.mem_append.mp hb with hb | hb
    · have hb' := List.all_eq_true.mp hfree b hb
      simp [pair_le_bits hbi hbj] at hb'
    · obtain ⟨hbc,hcolor⟩ := hextra b hb
      obtain ⟨hbound,hcard⟩ := cross_info b hbc
      obtain ⟨hjlt,hij⟩ := neighbors_valid hi hj
      let x : Point := ⟨i,List.mem_range.mp hi⟩
      let y : Point := ⟨j,hjlt⟩
      have hxy : x ≠ y := fun eq => hij (congrArg Fin.val eq)
      have hset : ({x,y} : Block) = decode12 b := by
        apply eq_of_subset_of_card_le
        · exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbi⟩,
            singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hbj⟩)⟩
        · rw [hcard, card_pair hxy]
      have hbpair : b = pairMask i j := by
        rw [← encode12_decode12 hbound, ← hset, encode12_pair _ _ hxy]
        simp [pairMask, x, y, Nat.shiftLeft_eq]
      have hfound := List.contains_iff_mem.mpr (hbpair ▸ hcolor)
      rw [hfound] at habsent
      contradiction
  change ((crossMasks.filter q).filter fun m => m.testBit i).length ≤ 4
  rw [List.filter_comm]
  have hp := (neighbor_pairs i (List.mem_range.mp hi)).filter q
  rw [hp.length_eq, List.filter_map, List.length_map]
  exact (filter_length_le (neighbors i) (fun j => q (pairMask i j)) r hs).trans h

private def fixed : List (Nat × Fin 8) := [(15,0),(17,1),(18,2),(20,3),(24,4)]

private def picked (w : Nat) : List Nat :=
  (crossMasks.zipIdx).filterMap fun (m,j) => if w.testBit j then some m else none

private theorem picked_mem {w m : Nat} (hm : m ∈ picked w) : m ∈ crossMasks := by
  obtain ⟨⟨b,j⟩, hb, h⟩ := List.mem_filterMap.mp hm
  change (if w.testBit j then some b else none) = some m at h
  split at h
  · cases h
    exact List.fst_mem_of_mem_zipIdx hb
  · contradiction

private def numbered (bs extras : List Nat) (w : Nat) : List (Nat × Fin 8) :=
  fixed ++ (bs ++ extras).zipIdx.map fun (m,j) =>
    (m, ⟨(w >>> (35+3*j)) % 8, Nat.mod_lt _ (by decide)⟩)

private def shifted (e : Nat × Fin 8) : Nat := e.1 <<< (12 * e.2.val)

private def colorLists (es : List (Nat × Fin 8)) : List (List Nat) :=
  (List.finRange 8).map (fun k => (es.filter (fun p => p.2 == k)).map Prod.fst)

private theorem colors_cover {es : List (Nat × Fin 8)} {m : Nat} {k : Fin 8}
    (h : (m,k) ∈ es) : m ∈ (colorLists es).flatten := by
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_map_of_mem (List.mem_finRange k),List.mem_map.mpr ?_⟩
  exact ⟨(m,k),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

private theorem colors_apart {es : List (Nat × Fin 8)}
    (h : pairwiseDisjoint (es.map shifted) 0 = true) :
    (colorLists es).all (fun ms => pairwiseDisjoint ms 0) = true := by
  apply List.all_eq_true.mpr
  intro ms hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  apply disjoint_check
  · rw [List.pairwise_map]
    have hd := List.pairwise_map.mp (disjoint_of_check _ 0 h).2
    have hsub : (es.filter (fun p => p.2 == k)).Sublist es := List.filter_sublist
    have hh := List.Pairwise.and_mem.mp (hd.sublist hsub)
    apply hh.imp
    intro a b he
    obtain ⟨ha,hb,he⟩ := he
    have hk : a.2 = b.2 := (beq_iff_eq.mp (List.mem_filter.mp ha).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm
    unfold shifted at he
    rw [hk, ← Nat.shiftLeft_and_distrib] at he
    exact Nat.shiftLeft_eq_zero_iff.mp he
  · simp

private theorem numbered_cover {bs extras : List Nat} {w m : Nat}
    (hm : m ∈ [15,17,18,20,24] ++ bs ++ extras) :
    m ∈ (colorLists (numbered bs extras w)).flatten := by
  have h : m ∈ fixed.map Prod.fst ++ (bs ++ extras) := by
    rwa [← List.append_assoc]
  rcases List.mem_append.mp h with hh | hh
  · obtain ⟨⟨m',k⟩, hk, eq⟩ := List.mem_map.mp hh
    change m' = m at eq
    subst m'
    exact colors_cover (List.mem_append_left _ hk)
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hh
    have hz : (m,j) ∈ (bs ++ extras).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
    exact colors_cover (List.mem_append_right _ (List.mem_map_of_mem hz))

private def verifyRow (s : Seed) (w : Nat) : Bool × Nat :=
  let bs := s.masks.reverse
  let extra := picked w
  let width := 35+3*(bs.length+extra.length)
  let packed := w &&& ((1 <<< width)-1)
  (pairwiseDisjoint ((numbered bs extra packed).map shifted) 0 && enough bs extra,
    w >>> width)

private theorem verifyRow_sound {s : Seed} {w : Nat} (h : (verifyRow s w).1 = true) :
    ∃ colors, checkColors s.masks.reverse colors = true := by
  dsimp only [verifyRow] at h
  obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨_, fast_color_sound (fun m hm => ⟨picked_mem hm, numbered_cover ?_⟩)
      (by simp [colorLists]) (colors_apart hd) ?_ he⟩
  · exact List.mem_append_right _ hm
  · exact List.all_eq_true.mpr (fun m hm =>
      List.contains_iff_mem.mpr (numbered_cover (List.mem_append_left _ hm)))

private def checkLeaves : List Seed → Nat → Bool
  | [], _ => true
  | s :: ss, w => withNat (fun w =>
      let step := verifyRow s w
      step.1 && checkLeaves ss step.2) w

private theorem checked_leaf {ss : List Seed} {w : Nat} (h : checkLeaves ss w = true)
    {s : Seed} (hs : s ∈ ss) : ∃ colors, checkColors s.masks.reverse colors = true := by
  induction ss generalizing w with
  | nil => simp at hs
  | cons t ss ih =>
    simp only [checkLeaves, withNat_eq, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact verifyRow_sound h.1
    · exact ih h.2 hs

/-- The guide picks any symmetry to verify at this prefix. A branch is omitted
only when the chosen symmetry passes the same check as in the initial walk. -/
private def steer (rs : SplitRules) (s : Seed) (w : Nat) : Bool × Nat :=
  withNat (fun w =>
    if w &&& 3 == 0 then (false, w >>> 2)
    else if w &&& 3 == 1 then (better [] s.pre, w >>> 2)
    else
      let choices := rs[s.pre.length]?.getD []
      let width := choices.length.log2 + 1
      let code := (w >>> 2) &&& ((1 <<< width) - 1)
      (better choices[code]?.toList s.pre, w >>> (width+2))) w

private def collect (f : Fin 5 → Nat → List Seed × Nat) :
    List (Fin 5) → Nat → List Seed × Nat
  | [], w => ([],w)
  | d :: ds, w =>
    let current := f d w
    let rest := collect f ds current.2
    (current.1 ++ rest.1, rest.2)

private theorem collect_covers {ds : List (Fin 5)} {d : Fin 5}
    (hd : d ∈ ds) (f : Fin 5 → Nat → List Seed × Nat) (p : Seed → Prop)
    (hf : ∀ w, ∃ t ∈ (f d w).1, p t) (w : Nat) :
    ∃ t ∈ (collect f ds w).1, p t := by
  induction ds generalizing w with
  | nil => simp at hd
  | cons b bs ih =>
    rcases List.mem_cons.mp hd with rfl | hh
    · obtain ⟨t,ht,hp⟩ := hf w
      exact ⟨t,List.mem_append_left _ ht,hp⟩
    · obtain ⟨t,ht,hp⟩ := ih hh (f b w).2
      exact ⟨t,List.mem_append_right _ ht,hp⟩

private def guided (rs : SplitRules) : Nat → Seed → Nat → List Seed × Nat
  | 0, s, w => ([s], w)
  | fuel+1, s, w =>
    let cur := steer rs s w
    if cur.1 then ([],cur.2) else
      match s.rem with
      | [] => (if s.big ≥ 4 && s.support == 4064 then [s] else [], cur.2)
      | m :: ms =>
        collect (fun d w => guided rs fuel (extend s m ms d) w)
          ((List.finRange 5).filter (fun d => validNext s (attach m d))) cur.2

private theorem guided_covers {ls : List Nat} {f : Nat → Fin 5} {rs : SplitRules}
    (hn : ls.Nodup) (hnd : (blocks ls f).Nodup) (hv : Valid (blocks ls f)) (hf : frameOK ls = true)
    (hr : ∀ rr ∈ rs, ∀ r ∈ rr, ruleOK ls r = true) (hb : Bad ls f)
    (hmin : ∀ g, Bad ls g → key (digits ls f) ≤ key (digits ls g))
    (k : Nat) (s : Seed) (hm : agrees ls f s) (w : Nat) :
    ∃ t ∈ (guided rs k s w).1, agrees ls f t ∧ (t.rem = [] ∨ t.rem.length + k = s.rem.length) := by
  have no (s : Seed) (hm : agrees ls f s) (w : Nat) : (steer rs s w).1 = false := by
    simp only [steer, withNat_eq]
    split
    · rfl
    split
    · dsimp only
      rw [hm.2.1]
      exact no_better hn hf (by simp) hb hmin _
    · dsimp only
      generalize hc : rs[s.pre.length]? = choice
      have hc' : ∀ r ∈ choice.getD [], ruleOK ls r = true := by
        cases choice with
        | none => simp
        | some cs => exact hr cs (List.mem_of_getElem? hc)
      suffices ∀ us : List Rule, (∀ r ∈ us, ruleOK ls r = true) →
          better us s.pre = false by
        apply this
        intro r hru
        apply hc'
        obtain hh := Option.mem_toList.mp hru
        exact List.mem_of_getElem? hh
      intro us hu
      rw [hm.2.1]
      exact no_better hn hf hu hb hmin _
  induction k generalizing s w with
  | zero => exact ⟨s,by simp [guided],hm,Or.inr (by simp)⟩
  | succ k ih =>
    cases hs : s.rem with
    | nil =>
      obtain ⟨h1,h2,_⟩ := complete_leaf hnd hv hm hs
      exact ⟨s,by simp [guided,no s hm,hs,h1,h2],hm,Or.inl hs⟩
    | cons m ms =>
      simp only [guided,no s hm,hs]
      have hd : f m ∈ (List.finRange 5).filter (fun d => validNext s (attach m d)) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, next_ok hnd hv hm hs⟩
      apply collect_covers hd
      intro w'
      obtain ⟨t,ht,ha,hx⟩ := ih _ (extend_agrees hm hs) w'
      refine ⟨t,ht,ha,hx.imp_right (fun h => ?_)⟩
      change t.rem.length + k = ms.length at h
      change t.rem.length + (k+1) = ms.length+1
      omega
private def verifyJob (rs : SplitRules) (s : Seed) (g w : Nat) : Bool :=
  checkLeaves (guided rs (s.rem.length + 1) s g).1 w

private theorem verified_profile {ls : List Nat} {rs : SplitRules} {d : Nat} {jobs : List Seed}
    (hp : profileOK ls = true) (hf : frameOK ls = true)
    (hr : rs.all (fun rr => rr.all (ruleOK ls)) = true)
    (hj : walk rs d (root ls) = jobs)
    (hc : ∀ s ∈ jobs, ∃ gw w, verifyJob rs s gw w = true)
    (f : Nat → Fin 5) (hv : Valid (blocks ls f)) :
    ∃ colors, checkColors (blocks ls f) colors = true := by
  apply checker_complete (blocks_bound hp f)
  by_contra h
  have bad : Bad ls f := ⟨(space_iff (blocks_bound hp f)).mpr hv, h⟩
  have hex : ∃ n, ∃ g, Bad ls g ∧ key (digits ls g) = n := ⟨_, f, bad, rfl⟩
  obtain ⟨g,hbg,hkey⟩ := Nat.find_spec hex
  have hmin (g' : Nat → Fin 5) (hg' : Bad ls g') : key (digits ls g) ≤ key (digits ls g') := by
    rw [hkey]
    exact Nat.find_min' hex ⟨g',hg',rfl⟩
  have hnd := blocks_nodup hp g
  have hn : ls.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have hvalid := valid_masks (blocks_bound hp g) hbg.1
  have rules_ok (rr : List Rule) (hrr : rr ∈ rs) (r : Rule) (hr' : r ∈ rr) :
      ruleOK ls r = true := List.all_eq_true.mp (List.all_eq_true.mp hr rr hrr) r hr'
  have hm : agrees ls g (root ls) := by simp [agrees,root]
  obtain ⟨s,hs,hms,_⟩ := walk_covers hn hnd hvalid hf rules_ok hbg hmin d _ hm
  rw [hj] at hs
  obtain ⟨gw,w,hw⟩ := hc s hs
  obtain ⟨t,ht,hmt,he⟩ := guided_covers hn hnd hvalid hf rules_ok hbg hmin (s.rem.length+1) s hms gw
  have hempty : t.rem = [] := he.resolve_right (by omega)
  obtain ⟨_,_,eq⟩ := complete_leaf hnd hvalid hmt hempty
  obtain ⟨colors,hcol⟩ := checked_leaf hw ht
  rw [eq,List.reverse_reverse] at hcol
  exact hbg.2 (color_result _ colors (blocks_bound hp g) hcol)

private def relabel (d : Fin 5) : Fin 5 :=
  if h : d.val < 4 then ⟨d.val+1, by omega⟩ else 0

private theorem blocks_relabel (i : Nat) (f : Nat → Fin 5) :
    blocks (outerLines i) (relabel ∘ f) = innerLines i f := by
  unfold blocks innerLines
  apply List.map_congr_left
  intro m _
  change attach m (relabel (f m)) = attachFrame m (f m)
  generalize f m = d
  fin_cases d <;> rfl
private def r1_1 : Rule := ⟨0xba7698543210, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7]⟩
private def r1_2 : Rule := ⟨0xb9a875643210, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9]⟩
private def r1_3 : Rule := ⟨0xb975a8643210, [2, 0, 1, 3, 6, 7, 8, 9, 4, 5]⟩
private def r1_4 : Rule := ⟨0xb7a695843210, [1, 2, 0, 3, 8, 9, 4, 5, 6, 7]⟩
private def r1_5 : Rule := ⟨0xb795a6843210, [2, 1, 0, 3, 8, 9, 6, 7, 4, 5]⟩
private def rules1 : SplitRules := [
  [],
  [],
  [r1_1],
  [r1_1, r1_2, r1_3, r1_4, r1_5],
  [r1_1, r1_2, r1_3, r1_4, r1_5],
  [r1_1],
  [r1_1],
  [],
  [r1_2],
  [r1_2],
  [r1_1, r1_2, r1_3, r1_4, r1_5]
]

private def jobs1 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [576, 2112, 384, 2304], [2080, 1056, 3712, 1344, 800, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 0, 0, 0, 1], [576, 2112, 384, 2304], [2081, 1056, 3712, 1344, 800, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 0], [576, 2112, 384, 2304], [2080, 1057, 3712, 1344, 800, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 2], [576, 2112, 384, 2304], [2082, 1057, 3712, 1344, 800, 224], 15, 6, 4064⟩,
  ⟨[0, 0, 1, 0, 0, 0], [576, 2112, 384, 2304], [2080, 1056, 3712, 1345, 800, 224], 14, 4, 4064⟩,
  ⟨[0, 0, 1, 0, 0, 1], [576, 2112, 384, 2304], [2081, 1056, 3712, 1345, 800, 224], 16, 5, 4064⟩,
  ⟨[0, 0, 1, 0, 0, 2], [576, 2112, 384, 2304], [2082, 1056, 3712, 1345, 800, 224], 16, 5, 4064⟩,
  ⟨[0, 0, 1, 0, 2, 0], [576, 2112, 384, 2304], [2080, 1058, 3712, 1345, 800, 224], 16, 5, 4064⟩,
  ⟨[0, 0, 1, 0, 2, 1], [576, 2112, 384, 2304], [2081, 1058, 3712, 1345, 800, 224], 18, 6, 4064⟩,
  ⟨[0, 0, 1, 0, 2, 3], [576, 2112, 384, 2304], [2084, 1058, 3712, 1345, 800, 224], 18, 6, 4064⟩,
  ⟨[0, 1, 2, 0, 0, 0], [576, 2112, 384, 2304], [2080, 1056, 3712, 1346, 801, 224], 17, 4, 4064⟩,
  ⟨[0, 1, 2, 0, 0, 2], [576, 2112, 384, 2304], [2082, 1056, 3712, 1346, 801, 224], 19, 5, 4064⟩,
  ⟨[0, 1, 2, 0, 0, 3], [576, 2112, 384, 2304], [2084, 1056, 3712, 1346, 801, 224], 19, 5, 4064⟩,
  ⟨[0, 1, 2, 0, 3, 0], [576, 2112, 384, 2304], [2080, 1060, 3712, 1346, 801, 224], 19, 5, 4064⟩,
  ⟨[0, 1, 2, 0, 3, 2], [576, 2112, 384, 2304], [2082, 1060, 3712, 1346, 801, 224], 21, 6, 4064⟩,
  ⟨[0, 1, 2, 0, 3, 4], [576, 2112, 384, 2304], [2088, 1060, 3712, 1346, 801, 224], 21, 6, 4064⟩,
  ⟨[1, 2, 3, 0, 0, 0], [576, 2112, 384, 2304], [2080, 1056, 3712, 1348, 802, 225], 20, 4, 4064⟩,
  ⟨[1, 2, 3, 0, 0, 3], [576, 2112, 384, 2304], [2084, 1056, 3712, 1348, 802, 225], 22, 5, 4064⟩,
  ⟨[1, 2, 3, 0, 0, 4], [576, 2112, 384, 2304], [2088, 1056, 3712, 1348, 802, 225], 22, 5, 4064⟩,
  ⟨[1, 2, 3, 0, 4, 0], [576, 2112, 384, 2304], [2080, 1064, 3712, 1348, 802, 225], 22, 5, 4064⟩,
  ⟨[1, 2, 3, 0, 4, 3], [576, 2112, 384, 2304], [2084, 1064, 3712, 1348, 802, 225], 24, 6, 4064⟩
]

private def word1_0 : Nat := 0x1a8c9b44aa458d281024106e19b9a65342988ca810083507e86b854429695195000350b384b6aa1614a1d01001f57949912a9163690d00203a8bf295b25222c6c61874002e15652c6c9488b199c21e020d42796acb89a161630c3a001a8bba3a3a5c4d0b0b88784380d42d7185a71888b10e05010d47b96adb28c222784c87208350ae3ac2d38c444aa3464006a0eb7ec6969c62221dc43620351563ab6628e068b11a8c804d41ba6ae14d44233849874043508d373d614d4423386c230e4350ae37175a863819584d076213514ebf1b9aa628e068e1b039195
private def guide1_0 : Nat := 0xaaa084202104221081500501442100aaa0280a08155015000
private def word1_1 : Nat := 0xd41adc31408b621000141703ac94b4c230aa3000106a0d6e98a045b10804020f83d194eaa232c4202028350f59598510a32a8d00005852f4b598510a3398500105a83f585ba9850964604020d455a7ccb6510ac0ee218041a826ba5a6118c422002028d7e35d2d308c388d00101a8bf18cb4c230aa3400006a32a558cb4c2303b84a0007d55d0991a6152d03814003517ea4b8d30a12c8c0a001a8c6df8971a61421dc43400350d6a643234c2a438e62800615ad6636191a6152707614603eb69a638a04cb40405010d415ab6e18a0458e6205010d415692e34c2858a6024005e3547525c69850a3388c800d415696638a04c877080804
private def guide1_1 : Nat := 0x1510801008108408420401011084221080540404108840a80a0288402a024041020
private def word1_2 : Nat := 0x1b8b1b28942c68c080084350b58ca250b1b10e00004bc234b45a1ac464008009b8a9a2c942b88c0900803ead6b0b250ae340e04000fab471ccd42b8d0381000351ab88c250b1d10405004faaf7668d8842da43040406169d2c6512858ce61040606e0e8d1750a6230804800d432ab88b6853188e021006a17d5c45b4298e21810803ea56a996d0a6340e04000d415623196d0a6154670000d4528aa996d0a60de01c000b87696323686a588e080407d6fd2969b42c2d21820203508ec558cb68530b611c0405c1956685a6d0b087710e000d453ba90c4da1a92d847010185a7f525c626d0d49cc23a180
private def guide1_2 : Nat := 0xa884200420108108408421020210422108442102180488421108420150040104221081500501442100a920
private def word1_3 : Nat := 0x5c0b6ab281b1190000025f8eaeaa5031b40e00000b813538502ea30840000b858622da14c0e4100401b850b4ea161464020001a8c528cba853188e080006a19a626d0d4874040200
private def guide1_3 : Nat := 0x29084204204210242e700a14210210210811c24421108108e1038040842042920
private def word1_4 : Nat := 0x3506b8628116c42000202e08d70c5022d295000005c0d74c5022caa0020006a156cc28851d10805000d4357330a214784a810002fc75cd98510a3a90c0a001a82ae2dd4c287095020005c2e70e2d9442b18c38a0006a156cc28851b10804800d465736614428f095024005c0aa8c714099465480001703723632d308c86c4a8001702aaa638a04ca32a40200faad712e34c287807024006a0b4b5ccc28851e1a84c080d4538eacc7140992b849840185a7cb8ba638a04c9cc30ca80
private def guide1_4 : Nat := 0x2a21002010210810040442100a80808205405000
private def word1_5 : Nat := 0x350b1b1ba142c42000202e05ab0b70234aa5000006a1236374285884020005c11c646e054a30840080faa79434b2158d03810003eb9a5a1a590acc81c80101ee57236374285a07020005c1aa8e36374284a8ec20006a1226c6e850b10804800f71b9494b74231a07024006a0d4a32dd08c2a8c80001a8caa3a32dd08c6238a800170352b196e846154640200d41b912e374284b23024006a2953225c6e85087e01c800faaf8d50b8dd0a1681c98401a8d5528cc5c6e8508e0fc0a80
private def guide1_5 : Nat := 0x2a21002010210810040442100a80808205405000
private def word1_6 : Nat := 0x350e164d09c620000401a84e164d09c620400401704a3309a147848010802e0ab9098156c40800802e0aeae426055b18600200b825198e046a52004000faa70d9422da01000006a0e4e1b2845954a00000f824f1b2845b10210000f824cca6851b10804000faa393329a146d218100037a9e464ce054b40e04000b823ea2e46585a95c238000d424632dd08c624008401f54dc32508b680401001a835370c9422caa3004007b9274c9422da01200005c0d4a52dd08c2a8c80001a848b864a116c48040803ea956613428da01200806a11cab309a146570900402e0554646e054b12c04000faadd5d1b2585634864c000d432942e3742843b1201006151eae8cc268519cc24c200
private def guide1_6 : Nat := 0x10408108108000042102108040004084080808840200000810101000
private def word1_7 : Nat := 0x5c1c2ca2138540000803516165109c2a0400001a8c6428855950200000d4570b2884e510200200d42acc28851c52004000b85cd98510a38a060100170d4c8510aba20400401a837390a2156561800003517e66428855958602000b865196a846150210000d465196a846510210000d4570d5022ca81000006a11ae1aa045952a00000d4539c35408b2b140000178c9e31508b2a0420001a8a993510a38a0480001f55f564d4428ea07020006a2fd193510a32b0e00001bd55e2de54286a07020006a0ad0f70b442d688e8a0006a1564d4428ca90020006a2d6c9a8851958004800d456e18a045950200800b8235c31408b265400001a8bf370c5022cac3004005c2a74c5022ca81200005c2fc9d31408b2b0c80001a8a8b8628116540900803515330a214654090000350754cc28851958640000d42b918e2a132543900002e1af4618ca213a3a8950002e05d4638a04c932a10000fadad98510a3a80809001a82ea6614428c3d1200006a0ab5b30a214746301200350ce45c6a85087a240000d45ce225b28856138750000d4539331c502643d1201005e0b4b56614428c3d4260006a16a6a8cc28851d12730200
private def guide1_7 : Nat := 0x104204204204210020102108108400000210810842010000102108100404421008000002102020208100404000
private def word1_8 : Nat := 0xb8270d2c856072000200b8250d2c856072010000b824e1a590ac0e4200401a84cc99c0a90e4000401a845cd4b215854b000003e1cb6752c856511c00200d425096c8560d2010000d416a1ad90ac2a7000001a844c8dc0a90e10800017065284b642b03b4200006a1aaa12d90ac8a3880001b868a3ab642b09b4080007d5954c3ab642b2a07700006a2a84b642b0a82200006a2a9096c856150410800b8226c6e850930800800d427a1a590ac2c5400001a8c9b869642b0a8e004005c122e37428499008000614d4a32d90ac384c20001704a171ba1424c8040802e089b1ba1424c2100002e19354c2c852951c40000b862d170b214a54b100002e19d47170b214a59c150002e0ca45c2c8528e2a40000d4544c8dc0a92c0809001a8cd2869642b0b07200007d7359c34b2159503822003508ec5d2c856162a08000f864d1c5d2c856511c58000f816952e9642b0b07201007c326ae869642b0a8e2c0007c334ae70d2c856580e58200
private def guide1_8 : Nat := 0x22040810840204081084000002108108420100102108100404421008000002102020208100404000
private def word1_9 : Nat := 0xd418d9442b0980080005c252d9442b2180201005c1c2ca213854000080350a165109c1a4000001704cc28851872000000b828cc28851c32000200d42a6428855872000200d4235c8510ab2a58000017066d321442ae88e001006a0c66a6118540040002e09d2d508c2a1000001705193510a30e4020001705193510a3864020001b84c9a8851930800000d415993510a32a5800001f55ab26a214750380000350896f2a1421c210000350562e16885ad11c10000b848cb4c230a80200005c0c8cb4c230980084006a1326a2146548000003509b26a214654200200350aba6281164c2100002e0ab30a21461c810000350998510a32a40000017057330a214658a800002e0898e2a1324c2100002e14e8632884e951c40000b82a638a04c952010000d45acc28851950440000d42ad98510a38a4011001a8ad98510a32a0801001705ab30a21464cb00000350756cc28851968600800d42a5c6a850952008000dc54696ca21584ea020003514b31c50264a82201005c16b198510a3265820001a82ad8cc288518ea240200
private def guide1_9 : Nat := 0x810204200042102102108001020420010204200000420421000020420000001084000000840000008000000000
private def word1_10 : Nat := 0x6a214590d44a0000001f5b0a2c86a640004000f7631164357201000006a1c28b21a8942000003eaec28b21a99020100035161a590d44a0400001a8ca98590d5c2042000170c642c86aa50200000b8238c8590d54b14000017050c8590d54a1008001a8cac34b21a8552800003715694c2c86ac54a10000fad85164353201000005c32851643522c0400007bb188b21ab900800003514e311643570c5000005c2a35164351281080006a32b0a2c86a454a00000d4175428b21a9862840003eaec28b21a9908010003eb59461113680400001a82ac28b21a8570800003dd698a381a2d0084000351562e28602995c210000b82c6bb1888b10804000f72df58e160aad2181000350b531ba582a154610000faf5a1b1ba582a640e54000fadaca30889b40404000fa956c28b21a9c2301000351514628e06887e010000d42666ae286029c5690c000
private def guide1_10 : Nat := 0x10000000000000000400004040101000
private def word1_11 : Nat := 0x6a14289a1a8940040002e06c44c0d54a1000001a870a2686a250800000d4350a2686a250810000b8254c2606a954010000b8266c84c0d54ad000001706a984c0d54a1020001f529c349a1a8d12800002e17354c2606aa53810000b82851343503a0000005c12851343521a0080005c0d88981aa8c2000003dc73b1130357207000005c3231184355282080006a0a70a2686a164a00000faead4289a1a990384000350ec289a1a88c8040003509944d113621000001f555c289a1a8d0380000350a98a4a1a2c42040003eaa931a6e82a340e10000b8226bb5888a30840000b8328d8e460aa94b100003e09955b9182a876810000dc1c9535b9182a8738d0000
private def guide1_11 : Nat := 0x80000000000000080000808020
private def word1_12 : Nat := 0x2e0ab64b1154a0020001702e46582aa50800000d426693444d280080005c14a6130355284080006a15689622b84004000350e2a6029a50000000d417132c157084000006a13289a226940040002e0d4289a1a9842040002e11a8582aa50000000b817543014d284000006a0b8a180a6942000002e0a370b0552a8000001704cbb6180a695a000002e06b70b0554a1000001464746e160aa712800002e0a350b0558a8000001702ea86029a30800000f71d5d50c053c81c00001a82e286029a50800000b8545c50c0530f9000001a82e286029b10800000d414e286029b10810000
private def guide1_12 : Nat := 0x200120
private def word1_13 : Nat := 0x5c0d4590d48a0000001704622c86ac50800000d4528b21a854000000350a14590d48a1000001b846d2c86a450010000b8232164356284000005c1530b21aa54004000350a1a590d42a1000001b85298590d58a1020001f0b1164356280000007c2988b21ab16000000350a14590d48a100000170ca14590d48b00200017085464356280000005e14a6321ad142000002e0a93190d52a1000001705098c86ac50800000d4286c64358ac0000006e1326d8c86b456800000d4232c64358a84000007b8ad4e8c86ae42a00000c29561b190d6391400001b85498c86a878000000b8284c643562c0000005e11aa321ad0c2000002f08d94c6435a345000005c118a321ab142000002e197a4c64354b45000005c32f098c86ac58c00000
private def guide1_13 : Nat := 0x1006000000000000000004920
private def word1_14 : Nat := 0x14654a3086a9c0800000c2b4653086b1c0810000a32a4c84354e0400000615a2659086b1cc800000
private def guide1_14 : Nat := 0x1000084920
private def word1_15 : Nat := 0x30b0a2c86a1c0000000
private def guide1_15 : Nat := 0x9090920
private def word1_16 : Nat := 0x2e0ac65831610000000faaae180b5c00000003505374b062c24000001702a4a602d310800000faa36c94c05a685400001a835c65831612000000bf64e32c18b840000007d4a8e180b5c02000003dcb595c30169a43000006a2a2a38602d61a800000
private def guide1_16 : Nat := 0x2001084000840002000000
private def word1_17 : Nat := 0x0
private def guide1_17 : Nat := 0x100201020
private def word1_18 : Nat := 0x0
private def guide1_18 : Nat := 0x20120
private def word1_19 : Nat := 0x0
private def guide1_19 : Nat := 0x100920
private def word1_20 : Nat := 0x0
private def guide1_20 : Nat := 0x20

private theorem shape1 : profileOK (outerLines 1) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame1 : frameOK (outerLines 1) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry1 : rules1.all (fun rs => rs.all (ruleOK (outerLines 1))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq1 : walk rules1 6 (root (outerLines 1)) = jobs1 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_0 : verifyJob rules1 jobs1[0]! guide1_0 word1_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_1 : verifyJob rules1 jobs1[1]! guide1_1 word1_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_2 : verifyJob rules1 jobs1[2]! guide1_2 word1_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_3 : verifyJob rules1 jobs1[3]! guide1_3 word1_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_4 : verifyJob rules1 jobs1[4]! guide1_4 word1_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_5 : verifyJob rules1 jobs1[5]! guide1_5 word1_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_6 : verifyJob rules1 jobs1[6]! guide1_6 word1_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_7 : verifyJob rules1 jobs1[7]! guide1_7 word1_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_8 : verifyJob rules1 jobs1[8]! guide1_8 word1_8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_9 : verifyJob rules1 jobs1[9]! guide1_9 word1_9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_10 : verifyJob rules1 jobs1[10]! guide1_10 word1_10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_11 : verifyJob rules1 jobs1[11]! guide1_11 word1_11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_12 : verifyJob rules1 jobs1[12]! guide1_12 word1_12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_13 : verifyJob rules1 jobs1[13]! guide1_13 word1_13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_14 : verifyJob rules1 jobs1[14]! guide1_14 word1_14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_15 : verifyJob rules1 jobs1[15]! guide1_15 word1_15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_16 : verifyJob rules1 jobs1[16]! guide1_16 word1_16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_17 : verifyJob rules1 jobs1[17]! guide1_17 word1_17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_18 : verifyJob rules1 jobs1[18]! guide1_18 word1_18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_19 : verifyJob rules1 jobs1[19]! guide1_19 word1_19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok1_20 : verifyJob rules1 jobs1[20]! guide1_20 word1_20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified1 : ∀ s ∈ jobs1, ∃ g w, verifyJob rules1 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 21 at hj
  interval_cases j
  · exact ⟨guide1_0, word1_0, ok1_0⟩
  · exact ⟨guide1_1, word1_1, ok1_1⟩
  · exact ⟨guide1_2, word1_2, ok1_2⟩
  · exact ⟨guide1_3, word1_3, ok1_3⟩
  · exact ⟨guide1_4, word1_4, ok1_4⟩
  · exact ⟨guide1_5, word1_5, ok1_5⟩
  · exact ⟨guide1_6, word1_6, ok1_6⟩
  · exact ⟨guide1_7, word1_7, ok1_7⟩
  · exact ⟨guide1_8, word1_8, ok1_8⟩
  · exact ⟨guide1_9, word1_9, ok1_9⟩
  · exact ⟨guide1_10, word1_10, ok1_10⟩
  · exact ⟨guide1_11, word1_11, ok1_11⟩
  · exact ⟨guide1_12, word1_12, ok1_12⟩
  · exact ⟨guide1_13, word1_13, ok1_13⟩
  · exact ⟨guide1_14, word1_14, ok1_14⟩
  · exact ⟨guide1_15, word1_15, ok1_15⟩
  · exact ⟨guide1_16, word1_16, ok1_16⟩
  · exact ⟨guide1_17, word1_17, ok1_17⟩
  · exact ⟨guide1_18, word1_18, ok1_18⟩
  · exact ⟨guide1_19, word1_19, ok1_19⟩
  · exact ⟨guide1_20, word1_20, ok1_20⟩

private theorem prove1 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 1) f) → ∃ colors, checkColors (blocks (outerLines 1) f) colors = true :=
  verified_profile shape1 frame1 symmetry1 jobEq1 verified1 f

private def r2_1 : Rule := ⟨0xab9876543210, [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩
private def r2_2 : Rule := ⟨0xba7698543210, [1, 0, 2, 3, 4, 6, 5, 7, 10, 11, 8, 9]⟩
private def r2_3 : Rule := ⟨0xab7698543210, [1, 0, 2, 4, 3, 6, 5, 7, 11, 10, 9, 8]⟩
private def rules2 : SplitRules := [
  [],
  [],
  [r2_2],
  [r2_2],
  [r2_2],
  [r2_1, r2_2, r2_3],
  [r2_1],
  [r2_1, r2_2, r2_3],
  [r2_1, r2_2, r2_3],
  [],
  [r2_1],
  [],
  [r2_1, r2_2, r2_3]
]

private def jobs2 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2080, 1056, 3392, 800, 224], 9, 3, 4064⟩,
  ⟨[0, 0, 0, 0, 0, 1], [384, 640, 1152, 2176, 1536, 2560], [577, 2080, 1056, 3392, 800, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2081, 1056, 3392, 800, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 1], [384, 640, 1152, 2176, 1536, 2560], [577, 2081, 1056, 3392, 800, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 2], [384, 640, 1152, 2176, 1536, 2560], [578, 2081, 1056, 3392, 800, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2082, 1057, 3392, 800, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 1], [384, 640, 1152, 2176, 1536, 2560], [577, 2082, 1057, 3392, 800, 224], 15, 6, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 3], [384, 640, 1152, 2176, 1536, 2560], [580, 2082, 1057, 3392, 800, 224], 15, 6, 4064⟩,
  ⟨[0, 1, 0, 0, 0, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2080, 1056, 3392, 801, 224], 12, 3, 4064⟩,
  ⟨[0, 1, 0, 0, 0, 2], [384, 640, 1152, 2176, 1536, 2560], [578, 2080, 1056, 3392, 801, 224], 14, 4, 4064⟩,
  ⟨[0, 1, 0, 0, 2, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2082, 1056, 3392, 801, 224], 14, 4, 4064⟩,
  ⟨[0, 1, 0, 0, 2, 2], [384, 640, 1152, 2176, 1536, 2560], [578, 2082, 1056, 3392, 801, 224], 16, 5, 4064⟩,
  ⟨[0, 1, 0, 0, 2, 3], [384, 640, 1152, 2176, 1536, 2560], [580, 2082, 1056, 3392, 801, 224], 16, 5, 4064⟩,
  ⟨[0, 1, 0, 2, 3, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2084, 1058, 3392, 801, 224], 16, 5, 4064⟩,
  ⟨[0, 1, 0, 2, 3, 2], [384, 640, 1152, 2176, 1536, 2560], [578, 2084, 1058, 3392, 801, 224], 18, 6, 4064⟩,
  ⟨[0, 1, 0, 2, 3, 4], [384, 640, 1152, 2176, 1536, 2560], [584, 2084, 1058, 3392, 801, 224], 18, 6, 4064⟩,
  ⟨[1, 2, 0, 0, 0, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2080, 1056, 3392, 802, 225], 15, 3, 4064⟩,
  ⟨[1, 2, 0, 0, 0, 3], [384, 640, 1152, 2176, 1536, 2560], [580, 2080, 1056, 3392, 802, 225], 17, 4, 4064⟩,
  ⟨[1, 2, 0, 0, 3, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2084, 1056, 3392, 802, 225], 17, 4, 4064⟩,
  ⟨[1, 2, 0, 0, 3, 3], [384, 640, 1152, 2176, 1536, 2560], [580, 2084, 1056, 3392, 802, 225], 19, 5, 4064⟩,
  ⟨[1, 2, 0, 0, 3, 4], [384, 640, 1152, 2176, 1536, 2560], [584, 2084, 1056, 3392, 802, 225], 19, 5, 4064⟩,
  ⟨[1, 2, 0, 3, 4, 0], [384, 640, 1152, 2176, 1536, 2560], [576, 2088, 1060, 3392, 802, 225], 19, 5, 4064⟩,
  ⟨[1, 2, 0, 3, 4, 3], [384, 640, 1152, 2176, 1536, 2560], [580, 2088, 1060, 3392, 802, 225], 21, 6, 4064⟩
]

private def word2_0 : Nat := 0x1a99533134e102c00004047c5a6cc56a840b0400080c2dcd066225461501000415c0cd533134c1a2c101020351518133134e10e00820406e1a988d6aa60c1604082002e3a308c6a2ac81609040038535a843402662a0400081f833ac46b55306231600080a314ec08c68a2e0c22c0010585372843402662a0404080a364d5b0868a2c4178410101852ab40c6a44c8548010103a82b5311ad54c18a518104006a7555a063522647054080811a9bab50151421e80208101a3568d4c42a444386a8081003ed4d75070a911605e104800fa15da1ae88528886aa1a302005daba8d68385488b184d430283518d50b09b40c160400203a82ae88b08a21c162c00003702aa8584da060b0408080d433ad85849a060b1604000fa95aa8584da06380408081d417ab94b09340c16c408005a82f532961268182d8810403dd4e52a8584da06702608401b8159a26056a118b02080a0dc33a568c0a2a0b462c0820170af195a3028a82f099040416a0ac6a660522058b4608001d45ce1ce1612a8188c38b0003ead78754cc0a440b650c580037066ea9981488168c581040350d686d4cc0a440b630c58201a82d6b533029102d8aa02080fd59a67ce98128816c85a302035073a75a99814881785c1304075075b9a2e05220ce11a08082d42bb4acbb024d0854c30e0807d7ea8fccd70251065c07c20416a1fd8da63a604a2058b461f800d43c72a6e68b814883385c07a20b718b70b56d40c160400211b846db0b55b40c162c000054637c6604e56811620101402e3548e161475a0708b040446a0ad598ea9620ca916040021f674d52b21430a0e1a9160017c0bcad31d52c419528c1011146d4cb4b8138e2043e8100808b8ea6a94c61471a0708e52080d1bea62acd11951c688c2721aa0370c8b45a125819160410805a866a91942250161c588000b517e2ab850861098b0e2c000d41b91a5aa1c70221d48210075056cab90a623702267087100ae05e3152d50e3811168c70101f537a9b1b5a2228816e218b0e03e0563aca6a6237022c45ac04075075ab385461450338468704235056c6e95a70871c0519c21d602
private def guide2_0 : Nat := 0x1554220200042000000021108420002a444011004000215004010100150885085000055522008666042a0202302a10a000aaa110810b3302155405014605542150000
private def word2_1 : Nat := 0x35d5a85a68c02c001000351ac68169a222a00040011ad36340b4d11340004040e14c8e82d3444160500001c650c6c1aaa220b8080080c29aec45a4cc0a808100028c99a2c45a4cc18458100030a6c6222d266054040a0017045cae22d2225462d000018536b811693226802080011adceb8818a221e804050011bd6558d02d3444c28c4000346d4a94350b4d1830e110080ea3585a112819160000103a8ba94c451064581020005c1e31305521c160800101a846c29828a0e0b1600000b83c6260aa4382c1010002e16b654051423460808011a851c853115419862100203a8d2b31069310a90200101b823732a028a11a31600001b8236685305141c862c02003704716a02a911a31008001d459a98988a20ca94008081d45c4c74451064581028006a11ba17414507118b020005c1ab998d02910e435204100b823718d02910e231604000d45791a6340a44398438b0003508db8c6814887118b400406a11b2e95a05221c4a2d18001f5ba56620d262198080a003a8c6ac5c40a4447843880007eacfba98988a20c8ec280081faddf1b995014508d64346000fd5dfa598b8814888ce61c2080dc356a1699128b0000080d452c350b4d18340102080518b7102d54441604020002e4cdb102d3444c22c0010185a6b111693302a4004080c2d2dc08b49913401020800d6bc6468169a22614604400bf64e534350b4d1821aac20405c337110d540c160400201a845b8886aa060b1600000b8235c28349831188040405c0aa7385069306435208080d4237466869a06231604000d45791ae141a4c198438b0003ea5fba528349831523020406a0eba16a069a10e11a04100d457b4b4b5034d0854c30e8006a2bda98696a069a108786e3080
private def guide2_1 : Nat := 0x5520a186604014330000030110100002110c4333024250140c3330210000a0660401010604221084000150866042000c0842000a9100433302150101181508500018
private def word2_2 : Nat := 0x1f08cc8d5aa864580020016a2966568d443924082000a8d69614291818b0004100d4535e2a450162c082000350a98e952a80b920808201f0b99b1ab140ca90008082d42ae5ad128871482020017c15ae5ad128873808040415c0ba5a914068b0008000b863296a3501a2c0010402e0cca5a8d4068b0208000b822e96a4501a2d00200030ab194b51a80d70080820170461ad1aa870582020006a3170d68d5439240820402e14995a3510e0b0208000b8346995a3510e0b9404000b85accad1a8870581400805c13b65ad1288705a3040000d4ad5cb5a2510e1ac204100f75719a9d5818a8001000bd06b8cd4eac0c520010105a8a6d86a6d306290208002b82319a9d58182d002000350a9b0d4da60c520808201f046cc6a6d306231080002dc23ad86a6d306231080802d46319b11aa88d481040017c35999b11aa88f081100817c1665b8ad5442a4101000bea56b2b9512888d543020016a1685d89d5442a41010402e05385d89d54422d1820003ead6a6b3548a02d543020806a292cdad48a065181108016e13b63b6225111a35404002f82ced8ed889444785c0202086a6529c4a320580000800d4d46b914640b00080001752294e251902c00104006b6529c4a320582000000ded14a7128c816080800146ae029c4a321502000407bb1b0a71260d540410001a8a5c053894643804080801a96558cd45c02c10002028d4c213295620b0404000c2d4c2b1928b824820404051ad3026522c416080800185459813291620b1600000a32ac98132916243160800017394d09c4a305481040800d6970889948b805a300080617276509928b105a3040000bb2a5911329170613408080f7634c4ca4c4aa808200030ad40a564a2e052041020035d0a959a8b805a0000805c11d4c4ca4c4a8c58000006b93814ac945c02d18004030ac9b13291702a02080001aead0b13251700b4608000c2d2c889948b81520040406a2b269899498954a304000616e66911329170294608800d7aacaa1c8a30548204040616a762a1928b105a304000614ab18563251702a8608080c2d2e9813291620b4608000a37d51a604ca45881f10b00006b4b90889948b805a3400800baa72e94264a2c44c2d180002ed543611132917043708c100d4591942250162c000020ae05c650695060b0008002d462e32834a830c80020816a2c8ca11280b160400005a8a5b85069306190208002b85b1942250162c100020350cc650695060b0208000d4335c28349830c82040407d699194225016e0080040beb4b94a0d260c7004100057057370a0d260c26200900570361710291118b0400082b853198814a88c582020016a318d98814a88e881040845c2985c40a44462c082000b518d85c40a44462c380000b50f530b8814888ccc3040015c2985c40a44462c0820403518d85c40a44462c3800403517385c41a54422c3820003eafe3632844a02cd43040407c2970d6844a065881100817d59d598d02910e1a4600082d4356576204a223328c10005a8bf1ccb8814888f093044045c19a6305281d160808001a8c9d5182510e990208100b8285460c443a2c1000202e08ea6305281d162c00001f0ab3aa304a21d262c0020170c4c8c148874581040007c355ac8c12887459a020005c11a6460a443a2d0022002e177554609443a2d8820002e15330c8c14887589a040405c19a6560a44382c1020202e195b1560944382c3820003eafe34cac148870d43040405c11b4cac148870587040006a13b2932b05221c161e90001f547566560a4438691810403ea9e8ac5582510e320e2c000fabd69cccac148871c43260806a2ab11a1b4c18a4082000b5151b11a1b4c18c4088040b506d68d12280b520800105702ad88d0da60c168c00005f53f56e141a4c1869180020b516574a11280b520410005f53f56e141a4c1869181000b506d70a0d260c520810101703dd8ca0d2a0c168c10001ee2f5ae141a4c1869182020350518e942250168d0080443e055ae5283498318a9040015c0dc8b70a0d260c62c440205a856b2ab122819521008205706acad5809444635182000bdc5e96b560251119cc208082fad3ac2e20522231c8c08005a866caa1710291118786e0002fad3ac2e20522231c8c08201f5f9d98b8834a8855070e0006a1ea6a31942250161e1b80403e055ae1ad08940cb15804102d4356651d8812888c3a3700017d5dd29b0b8814888ce61640415c0d654694068b000010017161951a56102c0020202e0f6a54693068b0400080b8339d2a349834582040407b9baca8d280d540800101a866b05469384380408080a3571845a54882c10002030f550ac2da66092081010146bab811693220b0408080d4266d811693222a1600080c2e54b7022d264417280820146b2b11169330290408080c2ea5ca11693220b4600100c2ea656222d266035841010187aa85296d3302904080801ae6d4a5d4cc02d00004006b91814a5b4cc02d18004035f757282d2644520810101a84ceae505a4c88a858202038d6d6222d2660548010101afacdac445a4cc0c518210028ca56ac2ea6605208101018568ca1585b4cc0aa18202035159d6c08b49911507040406a1532e6e045a4c88385e104006b99b2508b499111a3042000d755296c445a4cc10dc230402e073508713068b0404000d41d2a84369834c82020805c336a10e260d16040020170473508713068b1600000b864655086d3068b3400080b8535ca4349830582040406a13a5ca434983058b040007d53c6b948693061a1608080b8235c843498345a0044005c2a39c8434983519a020005c2a66390869306b13408080b81adca4349830582020806a13a5ca4349830587040007d4fd5b948693061a8604100d474733290d262c163808201a8a9a35ca434983059a0e0006a0dd116e521a4c182e88e0403dd4eb62a4369830d23020806a13aa97290d260c161d90001f53ad39b9486930638864c100d41adc28349831482020807d4fd5b850693061a4604100d41ccc650695060b4608000fad791ae141a4c18c838b0003eb7e8cc883498a5507020806a0dca96e141a4c182d88e0403ea5e36528349830d23040405c0e54e6e141a4c188dc130403ea73d0b8834a884723020806a352656cc41a4c421dc430403505597170a0d260c0ea470201f5a72bb1ae141a4c186b08e0e03eb5e9ac6620d2621388d18201a8b899656cc41a4c421dc436403511ca53a93060b0000402171b0a11a08384588000415dedb2308c4a10e482100410b8a81465450b02c08210007c9b519555300b04004001ad4585195142c0b16001001baada8caaa980582100400d5a3605195142c0b8608400c2b86846b51464290220102f85b1a362aa02c588000410d4a72846b514640b4600402faa95d2a54a02d50804040614e760853090660b4608400deaa63a54a9405aa1005002faa36950351460ac0420082a36a8c61465450b184701100b0b51ae308c4a10c3a90420051b3aa991846250870d60b04030b4b869503514608752210021ae56c35c0d18942c61388c4021f58542d555c02c4000402e0ceaa16a260d162c0000146509423515608b04044001ad4cc40b410660b16080001a94e50a16a28c8170c40201ee72952b55310aa10080801a94e508d6a28c8168c40201a87a9b0d69260c522c10001462ac344298483303aa160007c0ba5ca53a9306294608400c2d4cc8427128c10ea44020035359d6421389460ac862c100a3634ab4a81a8a3045ac460807d6f66ad4c053894640786e1500b81b1a3022888c588000815c0aae22c22887058b000016a2daca8c28a064688040415c19b2b50851405871620002f71bad6d421450163a8810422e06368b0aaa0c16084010170ab591161144382c9821002e0ee36161254182c5820003eb5e2ad8584510e1a0e2c000f8176c86b0928190e2c1080170c6995d3184940c8b390c100f72b614e85140cac0408088bf1babad1a14501639881100ae0d5b0c681488703a9040047d4dc8d91942250167118b000b515e44b8814888c3a9100807d4dc8d91942250167118b0403ea75519ad08940cb84a20102d42ba1c5c40a4446a46820412fc5db33b0b4225032730870423eb7e54d2e20522231c8c70101a87a9a9d31942250161e1b81c03ebaf3746546145032398a5100b50f2ba1b9c2d08940ce17058682
private def guide2_2 : Nat := 0x540000000000000000000000000000000400000000000004000000040101000100000000000000000040000000401010004000000000401010040001500000000000100000040404001500000000401004001501010100540501400054619866001998666010019810166010000181010100055980619981005998054040460540500055980619986660401666166601501016605405660150101011815014050000
private def word2_3 : Nat := 0xd443254da629160008001a8d2995369886481040007a253a54da621520010101e8d0e95369885481040007c11b4ca9b4c438410802035171b1369884580020005c25c6c4da621160010101a856971569884582020006a3436c4da621520410001a8469b626d310a30420080b8686d89b4c422c0820003518c36c4da621860440201a8d2971569884581040007d4ad697156988650b020006a11a6d89b4c428c1080203ea56a6d89b4c42a85810003ea5694db136988740b040407bb54746d306aa0004000c29811b1b4e10a40020203514d86a6d306290208000f42331a9b4c188c42000035161b0d4da60c46044200170d21b13698a5481040007c11b4ca9b4c43841080203e1a192a6d314a90208000fa95ad32a6d310aa8604000d4524db1369885181108006a0d54db13698851aa020006a19529b626d310a3d008080b84a8c0da60d16000010170d1181b4c1a2c0010002e18c4606d3068b0004100d4594a0da60c1604000017056c28369830582020006a1594a0da60c520800101a856528369831482020005c11b6141b4c18c4402020351a43506d3148b0200100d4690d41b4c522c082000350a5a620da621862010101a8d0c883698a4581040006a3ad0d41b4c522c3800003eb56b4c41b4c4328381000350a53620da621462010101f5ab53620da621541c00101f5ab53620da621541c08001f52b4b4c41b4c42e21820202e1944606d3068b0208000b8646230369834581100805c31a8c0da60d160400201704744606d3068b1600000b854644606d3068b3400080b81d4981b4c4a2c1010002e19192981b4c1a2cd0100035191a8c0da60d520410201ee47488c0da60d542c08001f547291181b4c1ae0582020350ac2ac0da6210e2008201a83952ac0da621163808001a839585581b4c432470104035072d4b82b4c422c70100035055c552e0ad3108b8670000d415552ac0da621523810101a82ad28ab03698845a3380007d59c72a5581b4c426b08e020351544686d306290208000d4546234369831181100806a2c2a50da621520400201a82ac4686d3060b4600000fad3ad8506d3062a0e00080d4546c41b4c42a40820003eb4eb6141b4c18a8381000350a93620da62146200a001f52b594a0da60c548c08001f5a7536141b4c1869181400350ac2ac0da621521008201f52b52ac0da6211c8c08001f5372b4c41b4c42b21820203eb57d0d41b4c5239181000350e9ead3106d31087d01c000d415553620da62146b010101a8d5154d883698843a6520006a0ab5194c41b4c421e1b840005d2274c699a0580000400b8c89d31a6681604002017e2984e98d3344302084001f52c2acc6a1a1182022007d5ccab31a22e5404001018568b0ab31a868542c00101a879e9518d1170b0281000a322ea60c69915182022005c3ac604e98d334680e04100c2d46c81a31a668541d001002ed4eaa40d18d3340bc239000b81d51623501a2c1000202e08b88b11a80d162c00001a85a15588d414871004100d41cb43588d4148b1c04000f8155686b11a829923810101a8d094e88d314a30208400b81d5485a11a629523810101f5abe85a11a629541c08001a8ab2361684698a45a3380007d6ad098d08d314aa0e05000fafb9485a11a629581c10101f5371aa42d08d3148ec238080d463f554c684698a43a91c8007d4de729742d08d3149cc239180
private def guide2_3 : Nat := 0x5400000000000000000000000001000000000000010000000100404001000000010040400015186600199804001810100055980619981005998054040460540500018
private def word2_4 : Nat := 0x1f06dcad1288b2481000010b98519ad5300b0200000a3222465554b1241000203515d8ea2510e290200002fae8ec44a22b540400001a8b6b9512888d482020005c0c3ab51a829528000005f0b5d8ea2510e611000082b8591d8894456a41000203e0d5ae544a223c22010101f0b318ea8d314a904000a0d41adbb6225111a380050081ad463451700b000000017508c68a2e01600080002e7518d145c02c08000028d6846345170490404000a332857228c116040000035298563251700b8600000d4388868a2c4540000101468c231a28b8148004040615308d7228c8520800101ee3542d14c4aa808000030ad052b25170290208000fae2ae72262954040000035c9852b251700b4600000fae2558d44c52a80a00002e151aa168a625168c000014672221a28b111810020051ad6118d145c12412002035e9954391460a90400080c29558563251702a8600080d7a2ca81a8a30548240040616a72221a28b111a3002005faa7a846345170434680400b8488c0aaa0b16000000570ae22c228870580020015c2c29c09a621160400005707644584510e430404008b8586b8134c422c080000b5195761611443924380000b51622c228870580000406a2c88b08a21c1600088017056c2c228870582000406a1c4584d5060b0200000b81d1161354182c1010002e19d2c28a034581000006a2976161354182c5800002e0b43585540c8b0400080d42a698c28a066182022005c143230aaa19160800101f5ab5a630a2819941c00101a8d22342aa02d480000415c2b8d181144468c001100b718d84d09a62c460400805a85a3342aa02d482000405c1575981144468c101100351615284d310a90200002d43b2274128871182020047a2c36609a621520400005a8cabb1a04a21c521c00005f058b7428a0a5482020006a2ad1d40944562d1800003eb56b5c4094446a8381000350ec2a509a621462008041a82ac2a509a621528c00005a8b614e04d310a90200202d45aeb46045111e10404404d45b0d70269885484000417b8ad6356025111ac8600082f82d8b7428a0a5482021007d6ad23a81288ac723000407d5ad6d66045111aa8604200d459694e04d310a90208220fa95ad29c09a6211c8c00141f5af5b1a3022888ce61400415c34a5a8d4068b0004000d4630d68d5439240820003d19c67275506290004002d452e1a9d4c18a40820002e0738cd4ca22cc22008005f058b9538a0a5482020007d5ad6b3152888d543020007c2cc6b8ab4c42a40820083ead7d23353288b1543020100d6235caa320580000000b8c54b854740b0200000c394152e151d12408200030ed046b85174290208000b832a07628c15404000002ec9846b851740b4600000a322540ec51828c4200002eea9503b1460a90404000c2d4e046b851742a86040001764ec053851740b4680000d46ae2d014e145d1a03a30002e123284aa02c580000016a2c29c15a621160400005a829b54865316430220002b8625460c443a2c0820002e18a8c188874581000005c11c5460c443a2c5800002e0a95583510e0b0404000f723a95583510e4a0e04000dc54da343a9831181100016a2c68d12a80b520400005a846b68d0ea60c521c00005a831c284aa82d482020007ba97a3283aa831507020006e2f6d1a2550168c0a00022e0ac29c15a6215210080057e6be6d1a19445931181000beb57d19421445639181000350e98ad650a511187d01c000fa95ac35a15a6211c8c08041a86b5464650651160786e0020
private def guide2_4 : Nat := 0x106619800660066000018000000661998198666000619800019980001980000180000000661998666066199866600061986600006661998000198000199800019980000066000000060000000000598660018019800060000001186600199804001810100046198660019986660100198101660100001810101000198
private def word2_5 : Nat := 0xb8395c44941d1608000002e6a571125074c82040005c13519a8941c160800201a84a3d4928382c1000002e0aa8cd44a0e0b0408000f427333512838a410004028cac519a8941c62081080170513d292508c582000016e2972529142b1608100017e56216324a70231000102b83519b11a508d188040807c1eb1db112508f088200815c0a94b55a060b0000100d422a52d56819241000402e054a5aad030580040006a1d98b49a060b0400000f72aa52d568192810100006b6210b44a700b00081001aa2852e489902c10004035ea91117144c8a220102002ea546514e01600000002e80a8ca29c02c0020002e06545c4d034582000000b8d08b8a2640b0400000a352222e2899064102000350e9d1a4d084582000007b9546c6ab421940808001702a52d568182c1000002e1995296ab40c17280000035350a5a913205820400061516852e489906858000030a732222e289906a18200028d61419453105800008051ae8506514c416001020035a4531a51320582000800b92a63b22640b04000001ad2298d289902c10200028d4d0634a264290400100d7da5031a913218880408051954687244c116080020146baa22352260c31008100a36a888d489822c10004035153a888d489832838004028daa223522608b0408000b814d1a1c9130470b000006a2a75111a91306507040005195c620e289828c40204030b932852e48990a838004035153a5031a91321c43040806a1c29828a0e0b0000002b85a53114419160010001a8ae94c451064c80040015c1d2584a20e8b0400000d43949612883a64100000b505c29828a0e190400002d418ca80a2846641020002fdab85305141c344010005706ab809283a2c100000350d2ae024a0e990408000f723a170145074d0b000005f91da170145074d0b200005c2b85305141c160000205709595014508c580040805c23aca80a28464c002100b50cc25849a160b0400100dc33612c24d0b0982002016e2c8d404942b160800005b8a9c541250ac582040005c2a95a80928462c110000b506385305141c620800805a872b2a028a11b11008100bf5ba32a028a119a0280802b8570ba0a28382c1000402e0ab85d05141c262010201a8cd464225070582000807d72ad464225070d07000805c1d51908941c160810001f5ab28e824a0e0e1600000f7656a8c844a0e1a0e08000d41ad464225071888040807d5aae564225070d23000806e1d35a8c844a0e137008100b85ad170291064584000815c2ca9c21128462c202000bebd589d809284638380000beb568e421128563838200035065a9c2112846c4402080bdc55953b012508ce23000817d59b2b2a028a119c4608100b83aa5aca80a284745c02080b506cc536d030580040005c119694db40c160810001a8465a536d032482040005c29b314db40c1600102017054cb4a6da060b1008100c2aa65a536d032888040805c0c74a75a060b00080001710d18d350816001000170365a536d03058204000518d0d18d350832081000170463a53ad030582040007ba98e94eb40c9404100017036cc536d030582040006a35465a536d03059a040000d4aa65a536d030d43040005c398cd4eb40c16001020170e63353ad030580040805c0d9694db40c1608100017046c3536d030582040007baf319a9d6818a808204030aa9b0d4db40c62201020170dcc74a75a060b0808100dc2b299536d086188040805c14a654db421160810001a8b919694db40c163810001f5caca654db421941c10001b8561b626da10a31008100d47ca99694db40c523810201855ad86d89b6842e218204005d5a85a68c02c00000028da354b4d110580040000d686a169a300b0008000173a142d3460160800001467a354b4d11058204000519d0d42d34603208100003549d85d68c02c10000028d7462969a220b0408000a36a1a85a68c12410200006b521616da300b0408000c2d450b0b6d180d0b0000051aa7a314b4d11059a0400051ab34350b4d180d4304000616c8d02d344416084000035b0350b4d18058204000519d88169a220b0400000d4266540b4d11150b000006a1336205a68886858000030b521296da30290408000c2d4ec68169a220b5408000c2d6606a169a301a4608000a354a505b68882c10200028cabd2a05a68882c70200035159b6205a68892838200030b9188585b68c0a8382000351598ac68169a221a0ea8000faeaea81a85a68c01f11a000350634434d030580000805c298d10d340c160010201a8a634434d030c80040806a0ca8869a060b0400000b81b2a21a68182c1020003506d88869a06190408000d41b1a21a6818641000402e06c8d10d340c2608108017ed4c68869a061a2008100d4631a21a68182c1000402e0a98d10d340c0e2010201a854c68869a06511008100b814a521b68182c1020003ea8d5290db40c1c2c000017054d9510d340c163810001ee2edb110d340c350c1000170a8a9486da06130420100fae74c68869a061a0e00100d42ae98d10d340c323810201b835531a21a68184ec020403518c68869a060b0408000fad31a21a6818680820003506c4434d030582000007d4bd0a81a685268580000350d1b110d340c166800001a836b4434d030c82040007d53a634434d030d0b040006e2a3634434d03099a040005c0a5290db40c160810001a835c8540d3429163810001f52e9b110d340c350c10001f5ce98d10d340c341c10001a8d5d4634434d03039a340007d73b518d10d340ca41cd00017054c68869a06071008100dc2b295034d084988040805c2c4650db421160800201a835c8540d3429163800201f5ceca540d3421341c0020170a919436d084582040006a156654434d03058e040007d73b295034d084d07040006a1985a81a6842c41080403eb9da634434d031c07040805c297a16a069a10a33440100b85511b036d084582080806a0e7642a069a148d1c08100fa976ca540d3421390c10201f5eac46c0db4211c1c10001a8d5aa654434d03039a1c0007d73a6ca540d3421a41c70001f52eca5a81a6842711820403ebaf5718d10d340c1cc470201f5af5fa16a069a10b88658100f8485c56d419160010001702e1754b5064580100806e2974b8ac88322c002100b50638a988a158b1008000b828e1751a5070582100805c0a51d2a941c162010001872adb1954941c1c2c10001a831a8e954a0e290420100c29b13b0aa508c682100016e0eb1c94a450ac58e040006a328d3b0aa508d484040847199b6336234a118e4620100d4236b8ed852284673082100b512951d4d084580000805c1c46c6ab421162000201f06652a3a9a10c90420100d4294a8ea68422c40200030f4c45d55310582000006a323622ea68182cd000002e0ca94b55a060b1008000d414cd88ba9a060b9408000a3296941c5130458804080518e4606a54c11620002017039da507144c11c2c0020146291a1a91304588040005c0d72941c5130470b040006bd4a620e28982a440204035fa54446a44c11a0840201a829ca888d489823a18804028c6aa888d489822c70200038a7531222352260871d280001a94e140c6a44c81c8c402017efaab0888b8a264437038100d4471a21a68182c000100ae0cd2988a20c8b0420000d43b4a62288322c10000237a5da531144191c2c000017029170185074582100006a118ca80a2846344020403514bb4a622883254108042350636540514231a08002117054c654051423163800201f5a7470a60a283838980100b7aa471504942b1c0840005b83aa72108942b163810001f546c654051423702010405a86a28c844a0e0d0408400fad79451908941c1c4c108017035551908941c163810001a8a5ca946422507039a1c0007b9dd628c844a0e0e6208400f7599a2e05220c8e0220202b81aa64e1089423163810009f03aca9c842250ac38e1c0006a0d51e4e1089423623810809ee7aaa632a028a119c4638100b87b8d4e270844a11d16838402
private def guide2_5 : Nat := 0x480040000044010000100000000000000000000000000000000900000004404000800000000000000008880880080000090000000000000000000000000400000000010000004010001000000000000001000000401000400000001004010000520a1980866040050cc0000c0440100001230cc33000ccc33300800cc080b30080000c080808002110cc4333024250143330210b30210000281981010118108840840000
private def word2_6 : Nat := 0x2e0919726d084582000005c1532e4da108b0400000172a8cb9368426810100035e9414a6d112482000000d551294da300b04000001ab88585368c10c4020003508a31d4da108b0400400b82c63a9b421160800001ee5518ea6d085502020005c113a3a9b421460800801a850a31d4da108b0480400a33aa065368890c40004028cac0ca6d11058200000519d50329b4448620100017e7288ca6d181188000800d5c88465368c10c42004006a858ca6d180582000000d621194da300b00080001aaa2329b460160800001854508ca6d180d020200051940ca6d110580000006bd28194da224904000001ac42329b4601600100003554465368c02c10000006aaa1194da300b0500000a363444da808b0000000a3546889b501160010001464a505368882c10000028cb0aca6d181482000000d5442b29b460160900000354ac66b68c02c1000003dc4ab194da12aa04040001ad56329b4601608000002ecd0b194da300b54000001ad88465368c02c12000030ad1a2329b460542c0000146ad442329b460526810001465487136a022c10000028cea21c4da80c31008000a3550329b444160800001a8a8a8194da224a0e000001ad88465368c02c12000030b51a2329b460541c00001a8a8c42329b460d01c100017088c61368422c000040350623184da108b1000100b8446309b4211600100017054c61368422c100000350623184da108b1008000f7588c61368426800104035061b184da108b1000100d41b118c26d084588200805c0a9484da060b0000100d432a521368190c4000402e054a426d030580040005c159884da060b0400000b822a521368182c1400002fd4a9484da060e0004100d4332d21368181c400040350e952909b40c862080201a8c6c09b4211600000017088d81368422c0020002e091b026d084582000005c11b604da108b0400000b82a8d81368422c1100002e0a99426d084582000006a1c46509b42116201000170a8ca1368422c1000003514a46509b421166800001a83119426d084588040006a3154ca1368422cd000003514a88ca13684264d020002e0a99426d084582000005c1146c09b421160a0000170a8d81368422c1000003ead546c09b421941c00001a870db026d084388040006a0b46d81368422c7000003ead588d8136843603820002e131ac26d084580000805fac46b09b4211c0008201a8451ac26d084382002005c163584da108b0400000bf2a8d61368423810100035089b584da10a30400400b82a51ac26d085182202006a1ca6309b4210e2000201f554a3184da108e0404400b8528c61368421c1001002e18d88c61368422ce000402fd6a3184da108e0404000d41aa98c26d08458e000005c31b118c26d08459c040005c2c28c61368421c1201003506a86c6136842a47000403506ab118c26d08548e200805c2ca6309b4211610002017046a3184da108b0500200b85a8c61368422c1000803eb9588c61368433038004035f6a3184da108e0404000faf5698c26d084707000007d72b118c26d086607040006a1ca6c61368428c4020803eb9586c6136842b03800403ea55b118c26d085643200806a0d98aada060b00080001a943195b508160010001a894e6ab68422c0020003508d31aada108b0420000d4234c6ab68422c108000350a994c6ab68422f40200035089b1aada10a30420000d4234c6ab68430c10800030b4a21cada80870420000f81ca531aada10c91c08000d4226c6ab68428c1080003dd9594c6ab6843a03820003514a82b68422c0000002e05584365094582000005c0a5610d94251620100017045ab086ca128b1600000d42a5415b421160800001a82ac4456d030382100006a1336222b68182c70000035055888ada06070420000d426654456d03058e000006a11a5315b4210e0840001b8a8c62b68422c10000035072a5315b421163800001f0a518c56d084382100006a1135315b421460840001f0a918c56d084382100006a294918c56d08459c040006a295118c56d0845ac040006a0e46546315b421163b800017039446315b421523810001b8a918c56d084582080007c0faa94c56d0846c6040007c0f5118c56d08468e040007d4aa8ca5315b4211d0ce0001f03ea35315b4211a9810001f53545694c56d0847700e0006a243aa8da148b0008000b8230eaa368530c1080003506435a8da148b0020100d4230d6a368522c1080003508c86b51b4290e2200201a844cad46d0a4382100007c0e521ad46d0a648e040006a118656a368521c420040350f2321ad46d0a708e100806a0cca98da170b0400000fa9332a63685d2808200028ca4a818da228b10080001f552b31b4681608000002ead08998da340b5400000bf548566368d08c10800007d529598da340b0420000a32d508998da34491c08000a33ca21598da34291c08000c2d472b0266368d0aa19c0002e0654446d034580000807c1195111b40d0e2000201f054ca888da06871100100d4290aa2368522c4020003508c5446d0a4582000006a3150aa2368522cd00000350918a88da14871008000b817542a88da14c91c08000fae3214c46d0a4701100806a1431311b4290e2000201a846c85311b429167000201a850c4c46d0a4388040006a11b214c46d0a459c040006a2986262368521d0080403e15646b11b4290e08404017039590a6236853247040403e07a88d6236852347020003ea5646c2988da148e8670000b81cac31311b429523820201f5371ca42988da149cc238100
private def guide2_6 : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2a80a0a0028a0000a000000128aa2a80a028aaa0280a0280400282810101281010100016619800600660001800000058660019980400181010004619866001998666010019810166010000181010100018
private def word2_7 : Nat := 0x3e121b1a4d0a6480000800b8131a55380580000007c0a36355a10c30020000a354686a44c11600002003746566d4e01600000003542a8c929c02c10000030b109592538148000080518d4446a44c1860040201ee4ad8c929c01c0080002fc90aa324a70430420000bf28858c929c08c0080402fd6c0546514e0868040201a866b094429160000001a830961268582c0000403505c25849a16070000402d4471504942b160000005a84e2a0928562c1000003511baa024a11a30000108d4170ba1228381c0080403509474125070380100006a1c51908941c0e0840001a84d474125071180100805c144ec049423160020005a851c541250ac582080005c14c9d80928468c0080412e16b654051423460820801a8b6b4e1089423c20821011704a335128382c1000003715ca54250ac582000005c0b654a514234608008017051a70d44a11c304010081702a328a700b0000000f83a5475342192080000146b0a0ca29882c00004006b4531d513205820000051ad4446a44c186200020146a888d489822c100000351534446a44c1941c000014654c41c51305188000806a3564445c51323407000806a214c145070580000005c232a028a118b0000100d438ca80a28461c000100b715c444250ac582000006a1385d05141c0e2000201706a321128382c1000003506a51908941c163800001702d464225071188000805c2d4e1089423160800009f5ab390844a158e0e00000b857538422508d182002027d71b195014508d607000807d5ab6270844a11b88600202
private def guide2_7 : Nat := 0x40cc33000cc00cc0000300000009050ccc043302000a066000060220080000604030040001330cc00300330000c000000241433010cc0800a198000180880200000998
private def word2_8 : Nat := 0x3751a85d74a02c0020002ef286a171d28430004100b8192a85b642b0c1010002ef640a16eb2823040400017155850b91943081040807b946a96182a230008000a35a1aa5c70a1880010403eaeb8816032a620404000dc151aa5d64288c1200002fdad6142e465046820020170aa3a8bac851181040005195a1c45c70a18410104006ea391176b28230404000172c509116eb28238608000e3595888b95941520020805c39cac88b658551a3040000fb556871171c2823c404100faaae20580ca9881010002fc556142e4650460500201f066a96a2db214c28c100017ea8aac285c8ca08e1a00402e16168165850580000806a116d0925088b0400000b85a634238c228c0800403514c2d02cb0a230208000fa9b6168165853802020805c1d6531258111604100017056c2988dc08c30404100b85a6260b64282c0800403515371304d214462c000017066d31305b214862c00201a8a4c4c16c850581040006a1aa4c4c16c85218b040005c15a6260b64288c1010403e0d5b2a60964288c5820003dd4eb4c4c16c851943020807c2d655124611460410001a856b2a072308e10404100b85aca81c8c228c080040351956551246110e8c00001702ad6540e4611470c00201f0b4b5448e045181040006a1aa4b5019084d1c3040006a29c6a62370228c0a0040350b58ea80984268d182000350a9b4b5019084f0b2020805c2aa634238c228c0820403518d50b40b2c288c3820003dd4eb6168165853107020806a2e6a368126851187040006a35655b1a049614863918001f0c6db0b40b2c288c3a00403eb4e8ac2d02cb0a0e468c000fad5a1b6168165853807460807d55aca81c8c23901010403508d45d42470221f0820002e08db4b8838e0443e1400807d72aa675404c213c41d18001a87aa3696a032109e1a88c100b8486a72b8111600002018564851990b41501000806a118234638ca1a01010403e0a5a5395b811920810101af4dc4c814150582000407c0ab6c4cd6c8505c30008051956c2664b0a0a410202030b563204cc6e141543020806a14b0a0e011a3a010202030b5b28460388aa02001001a94e4283804688bc200100d7a24c55810345182402000b96a650a16e328615404100f82d4d6a571845482020806156a608d18e3282a8604100d4168d95a35961446a810101f559d4608d18e32807d08c100c2d4d942301c45601040806a0eaa981382068e84c08080a33a9530468c7194308ec20806a2b6540e4611160400201a82ac2988dc08871600000d4294d4c46e045482040405c13b5c443258505a3040007d5ad2c68884c099ac208080d464dc2c534850581040807d53cad858a590a4a0e08080d42755858a590a0b0e08000d414e2b6162964282c7430003ea9e5652c52c851507040406a32b1676162964282c3f00403eb936620e5611580410201f5372b4b4238c223b0820203514e4634238c221d4820003ea9ecac6506590a2a861c000d41d5531a11c611529810101f54ed5a3850861099cc28c100f715ad31a11c6111c8c0820170caaa698d08e308870fa0100fafb8ab0c68471845607460807d6acb53298d08e3088e0fc1180f71aad2e20e3811c83808201a837559971071c08e1581c100
private def guide2_8 : Nat := 0x1548000010000000000044040000844040009080000000840000000401010010884210000542001210000108000080802108002a4401000242a02020085404040150140150850000
private def word2_9 : Nat := 0xd7d16c64c2d0860400001afd058c935a08c08000030ea8b6326168610404000c2e12264d2d0c40400001f0b644c9642a8d0000002fcb511324c68238080000c3a6244c9a5a1841000203e1659132590aa34000080a31b4189986343082028000d6d82a6498d0c404020003756d0a326168610405000d446a0269098b0000000b86653061815860008001a8b6260964290c080000351a35013484d181000006a1db1304b214c20808001a891a809a4262c0000202e0b42982cd0a430008080b81a6260b64290c100020351ac6a0269098b0201000b8154c4c16c852182400406a346e82690a0b0200000b82cec609302b0c1010003519cac126850581000006a2a6e560934290c58000037193b1824c0aa30208000d454e37413485118b000007b9ad2c8c12c85710b020006a2c6a824c09a30000080b82b0aa0b2c29840020203515b8a826109c30201000d41b1aa0930268d0000202e1532d4064213460504001a8d1b409a4288c080000350b46d02690a610404000d4672204d213460400001a82b391026909a38600000b8385b40c842a8c0a00003505595a049614468c00001a84edb1a049614470d000017056168165851182000405c12b0b40b2c288e0020203519b91026909870201000fad5a391026909e20e00080d42d4c68174851182028006a31b2168165851187008007d69d642d02cb0a620e05000fad8e54098427880800803eaad31305b214c8080a001a83958ea049813c29800101f0355b5a80984278630140035f0350b8e942180020000b8a81331b850c2041000185a1aa5c70a1880010002fdac0998dc28234100000a32a1c45c70a18410100035f6311172b28234004000bf54708d18e328434680000bf14c285c8ca08c0a000028ca94234638ca1870820003510b40b2c282c0000003514c68471845181000006a2a7110c9614c20410001705614c46e046182020006a298982d90a0b0200000d4334c4c16c85218b000005c1531305b214460808001f567531305b214c42c08001a85614c46e047082020006a2b2a072308a30200000d415614c46e0451c3000006a2931511c611460500001a84ec8ca0cb214470d0000170a8c68471845181040007d69d6168165853107020006a31b6168165851187400006a1d50d85a059614c23918001f555950391847202020006a11b4c684718443e1400005c2aca58ca0cb214868f20001f5b5aa64842728001000350550a16e328680208000d7a21a84480a72400202005d6981331b850c208401014758370d92942482020006a0d76c3a42135208080018558da2335b850550c080017044354b8e143400040407c2a34285b8ca1a1002020350b06d192c28680404000d47aed46484268d00800005ceab4445b70a18550100028ca10e22e3850c20840101afa8b11110429a94008080c2ac6d11a31c650550c0a0018556b0a1723282c0405000b82d6d11a31c650d1180a001a8b0b40b2c282c000020350a98d08e308a90400080d4395c2843084f088040406a2ca540dc611920410001a8cca624b0222c08000035055a540dc611170c00001a8c4c44375851481040007d4ad6c4c12c851543020005c1cb0a62370230c4020202e09b29892c088b0400080fad5ac2988dc08ca0e00080b8334c4c16c851188040407d6ad2c2988dc08e80e08080b81ce9624842a2c1010003ea8eb6162b6429283810003ea8eb2962b6428a83810003519588d858ad90a0bc238000fad9614c46e047404040407d556540e4611580800101f52b585311b8111d8400101a8c498a86e308a30880400faabab70a10c2131d840a001f53992849604d602020007d553a128375850761020006a0d54d8836e0454a6020007d53c55b1a049614590d18001a85698d08e308a90410080faa39585a059614590c10101f5ab52634238c2239181400351d554931a11c6110e1f420017058b2a072308874010400f71aa931a11c611c8380a001f5d7ab9b850861098ec315000
private def guide2_9 : Nat := 0xa40002000000080004900000240000000000200000000000000002202000014800100000010000840024200002100001010042100014900024000000800000000080004200124200002420000202008400004040101004210000
private def word2_10 : Nat := 0x5e85b1927340582000006bd416324d68230400000d7a9058c935a08c1020002e0a551925856182000006bd40a324d682304000001ba9028c935a1841020002e0a4aa32590ac30400100171a54664ad01608000017e28151992b42182040006bd4814649ad0460800200354890a3321684340081001728244c935a08c1000402e0ac89925855182000000b94122649ad0460810001704ec89925855182000800d6aa0c4cc31a08d0020403e09d8ab24b0a610400100f8186a66ba144608000014650489926b43082040006a0b96a64961446800020146aa831330c686140081001bd122649ad0160800001af5444c931a08c002000350e5a9925851182000000d4a0626618d04608100003532a66c2d0160000001e87a54c92c290c10000035e88a9990b41180040006bcc2132086a230400000a3140c4cc31a18410200005c8151986b40580040006a1d8ab24b0a0b0400000e35814649ad05408000017e28851990b41182040000dd42a334d680b0400000bf2a0a8cc35a10c102000350ac55925850582000007d5ab62ac92c28aa1800002fd510a332168230408000c294e051926b41523000000d6968851990b4310b040006be155904351180000000b902ab30c68230008000c3d110649ad4460800001b830aacd2c288c1000002ef910a332168234008000b8286a66961446080000035a8189986341182040000b9591324d68230400000c294c489926b41523000005dd6a226498d0460900001a82d4b5324b0a2354000001ad2d031330c682a4608000d7a8426410d446080000146a8189986343082040000d5195336168230400000d432ac559258503e2000005dd22146642d0468010001a8394b5324b0a234c000001aaa5031330c6823c408000d44722049a1316000020170b1c8812684c582000805c116d03210a8b0008000d438da049a14160800001a86ac68125850582040005c1131a05c2154600102017036168165851182000805c0db0b40b2c288c1100403e04ca81b084c380000806e3572a04c213860800201a846540b64281c0020003e163a812604c382000006e2aae20498138608100017044ca816c851180040805c2c8ea049813460800201a82ab31030c09e10408800b842a034d098b0000000d42853059a14160010001a86e260934282c1000003e1635012684d182000006a0a853059a14620810001a850ba0b2c282c1000002e1d53182cc0a8b0408000d4272b049a14160800001a835395824d0a0b6400000dc28ec609302a8c1020003ea8d85d059614348c0000170ecaa630598156268100017050a80d34261c1000002e1542982cd0a430408000d42713049a140e0800001f5a9b89824d0a0e8600000dc54e260934288c1020003ea568d4049a131c8c00001f5672853059a14650c100017090a80d34262c0000402e0ac2982cd0a0b0008100b8526260b64282c1000402e1635012684c582000006a0a31305b214160810001b8b235012684d182000805c2d26260b64288c1100402e0a42a034d09870400100b835614c1668503c0040806a1131305b2140e0800201a875131305b21486380020170a8c4c16c850382040007d6ad1a8093426a8380000350e946260b64290c7020003509131305b2140e8010201a87548d4049a13463800201f5faa26260b6429c03820403e121541a604d180000806a16655061813460010201b8d5c5413084d182000807c2c6a824c09a30400000b8145a80c84268c102000351bc6a824c09a30401000bf6a4b5019084d920020806a1685a059614460800201a8ab42d02cb0a230808100d428e440934268c100040350ea8e440934268c7000402e0d16d03210aa30408000fa94e368126850723000006a356ac6812585118e040005c1626340b842a8c12004035f4eb0b40b2c28991800403dd8d96168165851907400805c148ea0498134a0800201a8aab31030c09e10408200b82ae54098426941000402fc55ae540984269a180040351518982d90a250408000f41ca3a812604c3a6000007d56aab8812604d343040005f9526260b6428990010402e07291d40930268d3000403eaae4d98818604cb61048000faa1222dd650160810001a84ec46c30268c00200007d509116eb28230408000f82722369a13160010001f029ca8ba5852182040006a13b5190c09a30008000c3d42445baca18410200005c8350b92940580040005c0a9542d96151608100017e69850b91941182040005faa0d42e4a50860810001f029c58da684c582040007b99ca550b65855543040007a0a754361c1346081000035aca6142e4650c42c100002e41a85c94a08c002000350558a96cb0a230408000bbb4c285c8ca08c12000007d5071172c28230408000dc14e446d34268c10200030b5182445baca0a918200035053b11b0c09a340080001ad4609116eb282a4608000c3aa1d45c94a18410200037053911b4d09a30408000fae3558a96cb0a620e08000d414ed46430268d0020002fd534c285c8ca08f1020003510b42b2c282c0000003506168565850580040005c09aa02d90a8b0400000d434e22192c282c102000350cb5058e845182000006a1a7110c96146208100017051b221302a2c1000002e1d46c884c0a8b0408000f82a5b42c94222c1020002e0538d9109815462c00001ee29c8d9109815642c100017050c68571845182040007bb2f2b2212c2a691800002fc5e5632212c2ac8582000350a1a846e044382000006e1566a0e4611860810001a844ca816c850382040007d59a6540b6428a83800003506b4e22192c290c7020002e0a975091c08a30408000fa954ba848e044723000007d6bc9c44325851943040006a1485311b811160810001a846260b64282c1000003eacd31305b214642c00001a844c4c16c850582040006a3544c4c16c8505b2040005c1131305b214460810001f56a931305b214642c10001a844c4c16c850382040006a1d44c4c16c85218e040006a1328c4c16c8503aa040007d7550d31305b2141cca18001a874a31305b214463810001a8752a4c4c16c85218e640005c156540e4611460810001a84ca81c8c228c1000003eb566540e46111c8c000017044c4c16c851182040005c0d55c4432585118e040006a1435311b8114680100017055d7110c961446c8100017054c68571845182040005c0a6ac6442585518e040005e0e5a36442605518e040005f957568d91098151cc918001f059a959109615469810001f045dcac644258543aa640006a2a6540e46114a0810001f52ea6540e46114d0c10001f5e6a31305b2144c1c10001a839ea9c4432585218e4c0006e0ea8d4c46e0451a6040005c355157110c9614465b10001f04e446d34262c00200005cd06d1925280b0408000f82aec46c3026a400204007bad11a31c650460840201704e546534262c0020003e055711b0c09c90408000d42aed4643026a400204005d64a222db850c20840201a855a86c34262c00200030ed3099925282904080001baa1b86cb8a02c1020003d053d29d0c09a90408000c2e653119b2c282a1608000f8155a86c3427241020003e053aa1b0e09a90408000c2d653099925282a8608000d4235a86c84262c00204035055899ad90a0b0408000bf35204cc6e141188040806a1435a86c84270c1080402e0538a994e098b0408000fae355899ad90a4a0e08000f8195d50d8704d182100806a352a40998dc28680e08100d7ab1aa4060a8a4002040350556a990c09a90408000a315204cc6e141501400800baa61b46494a08c4020403e053911b4d09a90408000c2d6506d1925282a0e08000dedf9d88d8604d501400800bab2a88d18e328265208100faa96308b0c153202100806a0a72a329a135808100018566aad53218131d841000185373b5190c09a640201001aea5481331b8501d85002017086a669614160000001a854a8ec8c222c0020003ea8daa36e0455020000051aa8117098d05208100017054b50b2c2a2c10000006a882d42cb880b0408000d428635638c22a41020002e159a5a85961516a800001856a905a859710542c100002e5084c821a82c10000028c8831330c68490408000d4286d51b7022a41020003dd4a2c28c31110ea80000185b9a8117098d0550c10001a85294e56e044582040000dd3899965280b0400000fab36c4cd6c85150b0000061d5613324a505208100018568c81331b850542c1000037e9c4ccb2940582040007d72a6c4cd6c85250704000616e2a04cc6e141507040000b9ddaa81331b8508639500014644189986341482040007d4b2ac00889aa0400000f76a41899863403aa000006f5135395b8115409000017e46c8117098d046a810001a854c6ac71845482040006171a816a165c41507040006e2b4696a1658551aa040000b9d57105a859710463950001852990a10444d602040000d5568189986340761040006a0ea8daa36e0454a6040000d694ac8117098d086a930001a8d0b40b2c282c0000402e06c2d02cb0a0b0008100b8135405b21516080000170aa34442604c582040006a1d2d40e3a11520800201a82a468884c09b11008100d42d0b40b2c282c1000402e0cd85a0596140e20102017054b68492844582040006a0e51b22934282c7000002e0eab634092c282c7020002e0a131a11c611460810801eec6d85a059614541c00201f5ca9b0b40b2c28e03820402e0a43506dc088d0400100d4596968471846484040805c1132a05b2141a0810001a8ac99502d90a071c00000fabd5468884c098e8608000d42b4b8838e045482041007b8ab4b8838e044723000807d5aaa468884c099cc208100b82aca624b0222c102000350994c492844582000007d4a6ca624b02238580000350a96a071d08a90408000faaccc2982cd0a1a4608000b82a63a238c222c1020002e0d150b80b2c2a2c7020003dc9e52b8092c2aa83820003dcf24642e02cb0a9a1c8c000d454ca6249422341020003ea734ca624b0223a1820003ea5e45a81c7422391820003ead694c2982cd0a328638000b83b214c46e044388040805c13653125811160800201a835485311b811163800201705594c492844582040006a0d5214c46e04458e040005c1d26260b64288c4020403eb95b214c46e045c07040805c2a6ca624b0222c2020403ebf55214c46e046607040807d7eaa14c46e044707040006a1fc6a85311b811863870001f5faa26260b6428b03820403ebd52ac85311b8111c1f80201a845b2a072308a50420100faa6ca81c8c22b01000403eab56ca81c8c22391800403ea898982d90a2c0408000faad6468884c098e4608000faa34b8838e045602400806a11b6468884c09b15808100d42b4c68471845482041007d71aac2d02cb0a2c0e08100fa9cd46d024d0a0e4608000d45ce55634092c288c70e000351722e1681658511a6042007d72b29b0b40b2c28e03a60403dcb36540e46111c80202017046a6ca81c8c23156020402e0e946260b6428947020003eaf535468884c09a68638000d41ad62e20e3811529810401ee772ba468884c099cc298100
private def guide2_10 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000010000000000000000010000004040400400000101010040404000400000000000000000000000000000000000000400000000000100001010010000101004040010000000000000000010000101004040040000010101001000000404040101010000
private def word2_11 : Nat := 0x1f15058cd35a02d0020002e0a55192c8561820000061cc0a334d682904000001f15028cd35a10d0020002e0a55192c8561820000061cc0a334d682904000001aa5428c985a10d00200006a4589986341182000007c2d31330b0aa340000001ad40c4cc31a08d00200030a84a9930b43082000006a3cb532590a234000000a3540c4cc31a1850020002e15ca813084c582000005c118d02e10aa30008000b8185a059614460800001a832168165850582400006a1ca813084c380000006e2b95026109c30400000b822e20632154600100017030d40d30268c1000002e15331030c09a38008000b82653061815160010001702e260d34282c10000037061501a684d182000005c0a653069a14160900001ee6998c186055501040005c322e560d34282f1000002e09331830c0a8b4008000d42661741658511aa000005c156998c1860551b8040005c142a034d09870400000f854ca60c302a1e0020002e05c4c1a6850382000005c1d2e260d34290c7000002e05329834d0a070480000f83a61501a684d18e000005c1d2994c1a685308e040006a142982cd0a0b0008000d43b1304b214160800001b830a80d34268c100000351558982590a0b4008000b82854069a130e0800001a86a14c1668503c0040006a158982590a070400000d43aac4c12c85218e000006a12b1304b2140e0900001f074c2a034d09a31c00000d46ad58982590a611c08000f842a834c09a30000000d42855059614460010001b8ae2a0984268c100000370e1541a604d1a0000006a2aad404c2134680100017050b40b2c288c1000002fd542d02cb0a260208000b8272a04c213460800001a879395026109a31c00000dc2a6340b842a8c12000037b4e85a0596144c8c00001a874c85a0596144639000017050d40d302694100000351542d02cb0a610808000b8272a04c2134a0800001f52ab95026109a68600000dc646a60c642a8c2200002e0f186a069813469800001f546d6620618134d0d000003eb4468c75940582400006a13b11b0c09a30008000c3da23463aca12412000005d540998ec280b400800017281aa5cb0a02c14000035053aa1b0e098b04800001727540998ec286154080001720d52e5850460010001afea054c759411a0040000d4a0e22e5850540410001a83dd88d8604d18240000716a38468c75941523400000b920e22e5850470010001a83dd88d8604d182400007bb558468c759403e2400006a0c2d0acb0a0b0008000d432d4163a1146080000170aac444658545a0040007bb29591196155404100017e54c68571845502020007c1332b2232c2a8d5000002e0b15632232c2a8dc02000350a168565850382000006a1585a1596140e0a00001f0b4b8858e0443a0040006a0b45c42c70228c700000351595622232c2b847020002fd6d298b1c08aa0208000b854614c1ae8505e2000005c1131306b2141680100017059931306b21446e010001eea4c4c1ac850701040005c13aa14c1ae8521ac040005c13a8c4c1ac8511ac040007b9678d31306b214c4e038001bd6614c566851301040006a0b2a0b0d09a30400000d43c614c56685118e000006a1135316381146090000170459b1111961546b0100017e54c68571845302020005c3146c644658551ac040006bd7c6564465855623040005c163f1b191196154699c0001702998858604d184040007bb9aa168565853207040007d5ab4b8858e045307400005fab316b111196154c3b08001f04ec46c3026a400200006b688d18e328230420000d4276a32181352001000146b4468c71943082100005c156a990c098b0008000bf590285baca08c1080003d055729d0c098b1008000dc14ec674302a8c40200028c9d50386baca0a5502000350556a990c09c31008000dc14ea664302a8c402000351a950285baca1a038200005c8350b8e940580040005faca142dc6504608400017e50350b8e942182100007a0c754361c13460840001a8d4aa142dc650d01c100018541aa5c70a0a400200006aa88d18e3282304200001ad41c45c70a08c40200037b7bb11b0c09aa0280000fad6b08d18e328075480000d4541c45c70a1a020200030a6bb5190c09a64020000a35ca88d18e328614c20000d442d02cb0a0b0000000b8185a059614160010001a865a81c7422a41000002e14c2d02cb0a231008000b8285a059614160800001a866168165850388040005c1c31a11c611462010001f5c6c2d02cb0a2a0e00000d43a8c2d02cb0a291c08000d4285a0596141a0800001a8a6168165852484040006a2d2e20e3811521010001f52a971071c088e4600000faad4c2d02cb0a2c8608000d4230a81bac221c1080002e0595418604c582000006a0d50a81bac222c700000350896a871c08a30420000d4668c2a02cb0aa91c08000d42263a238c221c1080002e15a50b80b2c2a2d602000350f230b80b2c2aa47020003dc8e5642e02cb0aaa0ee0000b818caa0c30262c1040003ebee50a81bac23303820003dddd45aa1c7022b03820002fd99aa42a02cb0a8e1d84000b83b4a62470221c4020002e0994c496044582000006a0d54a62470222c700000350e18988e508a31008000d41aad29891c08a91c08000b854ca624b0222c2020003eb9d54a6247023303820003ebab4626239422b03820003ea6a2ad29891c088e1d84000d4330aa0b2c28a42020003ea598818604d602000007d51b0aa0b2c28391800003eb5171071c08ac4008000b8234d8886cb0a235808000d42a634238c22a41040003eb8d50b40b2c28b03820003eb8db0b40b2c28391a0000350f294c2d02cb0a291c98000f76acc40c302638201000350e9d0b40b2c29847040003e06aa5c41c7022947200003dcb594c2d02cb0a2c8698000
private def guide2_11 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000400000000000000000040000000000100004040040000404010100010000000000000000000000000000040000000000010000101004040040000404004000040401010000
private def word2_12 : Nat := 0x2fca889926341182000006bc36a126c4218000000615d0a12444d180000000b9511324c68610400000bf2a1464c2d0460800001a895ab0930262c04000005c984e126c40580400000d52a1464c2d0860900001870d0849b13460000001af61584971046000000177d444c931a08d00000005d836a126c40580400006a3bb5424c09a30080000bbe9444c931a08d00800035f43aa12cc42180400006beb15424b88230080000176b444c931a189001000350e368126850580000806a158d024b0a0b0400000d44762049813460000201a856c68125850582008006a2475024c09c30000100d4395024b0a070000000d428ea049813860800001a88e440934268c000040350ad71024c09c30401000d446a024d098b0000000d4389824d0a230000000d42713049a14460800001f591d8093426a80010003509e9412604c580400005c12763049815160900001a8b1a80934261c0400003509c4c126850380400005c12713049a1486090000170b5a80984262c000040350ac4c12c850582000006a1b89824d0a230000100b82b6260964282d0000402e1ad6a026109870100100fae713049a141c0008001a852c4c12c850382800006a13713049a140e01002017052d8982590a074100100d448d4049a13460000201a87150496144600000017055a80984268c100000350dc5413084d180008006a15ad404c213460802001a88e368126850380400806a3391024d09870080000d42b634092c281c120000351e3b1024c09a30080100b86aec681258511a0080806a248ea049813c20020201a8ce54092c288c004000350a475024c09e10410000d446e540984268c0044002fcb4ae20498134d01002002e4252e195a08c10000006ea845c32b43082000006bd086b869684304000001aab41ae185a10d00004005c84a5c26b41182000006f558297098d0460802001464222e135a18410000006aac08b84c68610401000bf28297098d046080000170b117096154600000002e5022e131a18410000037aa835c30b41182000006a15c6b8610b430400000deaa157098d04608000003529d06b86168621600000f84a8b84b0aa30000000bbe8117098d04680000003542d2e131a08c100000350b4a5c258591a00000051957052e131a0a91800002e0a545c25857082000005c1588b84b0aa34000000bf656045c263411e2000005c158c884b0a8b0400000b83b191096154600002017ecec64425855501000806a1c4442684c380000005c1468884c09c30400000b8570a10c213460000201707234442604d1c0000806a2b4443284c580000006e2d68886509a30400000b82d5910c615160800001705632218c2a8c1000002e0cab1910c615466800001a855a22194270c1000003509c4443284d182000007d6a35a2219427883800002e1252c42c854580000805c158588590a8b0400000b82961621642a2d0000403e0a4a588590a878000100f82b0b10b2150e0800001f03958588590ac31c00000f816ea621302a1d00004035072961621642b847000402e1234442604d180000805c2c68884c09a30400000b85d1a22130268c1004002fd9c6c884c0aa60200100b82ad9109815460800001703958c884b0aa31c00000dc2b632212c2a8c1004003e072b632212c2a8c7004003516468884c09e10800100d42711109a134a0800001f56ac68884c09a68600000d45ae14218426950000403ead5b1a22130269a1804002fca889d26341182000006a158ab2590a43040000017282a7098d0c208000017e5428c985a08c1000002e0acaa32590a8b05000001aa5428c985a10c120000350ac5592c851182000005dd408b84c682340000001724242e935a02c1200002fc9510ba4c68230480000d42562ac964290c12000005c9408b84c68610480000d427110c9614160800001a872a04c213460000001704e22192c288c1000003eab46c8a4d0a2a0404000d42761149813160100001a84ac64525850582400007d6b88864b0a0e0004000d42b1a22130261c1400003515ca813084c380400005c128d1109813860900001a88ea10981316000000170529421642a2c1000002e0a32842c855182000006a146d0a4d0a0b0400000d452a3685268505e2000006a13b10a4c09a30400000d432ac6852585119a000006a1475084c09c30400000d4272a0c96140e0800001a865475084c09c31c00000b8272a04c213460800001f52ac75084c09e20e00000fadad404c213540008001f576c4c12c851502020006a1ab1304b214160900001a855a80984262c1000003506ab1304b214178800001a84e262934288c1000003519ab1304b214466800001a85ab5013084c382800007d557150c96141c0808001a8ad4b1304b2140eaa00001a849c4c526850382400006a1d4ac4c12c85218e400006a1468884c09870080000b8551a22130261c1200002e15468884c09a30480000b828d1109813460800001704e22192c288c1000003506a8d1109813463800001a84e2a0984268d0000002fcae8d11098134c8c00001a84a364526850382400006a12721149a130e0900001a8c528d9149a140ea900001a849d8452604d1a0080006a1176c645258503aa400006a158d1109813c208200017055c44325851182080007d72b634442604f107080006a2c72a04c213468020001f56aa8d11098134d0d000002e4244c935a02c1000002fd6511324c68231000100d7a12a6090d49208000002eb28899263430880008061d40a324d68290400000dea944ac931a08c10800006ea40a324d68610420000b829546496151608000017eb6851930b41188000805c149546496158608400003552d0a326168434020100d7a1116090d45208000018556045c26341482008000b94122649ad0460840001bdb6511324c68231080100faaa222c121a9a01040002e0ad8117098d0d00822001856118c9710540000001465022e131a0a41000003511daa12604d180100005faca226498d0460840001afac23192e208c00800005cac08b84c68610420000170654659880b0000000c3d814649ad05208000002e41b50936202c1000003509daa12604d48200000616a7444c931a0a858000028c832a32cc42482000006153a1424889a90400000c2ace889926341543000006a256ac24c098b0020000bf59428c985a08c1080002e0ab5612604c5820000061d309c24d88290400000c2d4e851930b4150b000006a14ad5849813860840001af5584e126c41182100000d6a72851930b43107100000ba865465988230020000a355022e131a0a412000030a835612cc4148200000519308c64b882a4000000bf236045c263411aa000000b950da849b10460840001bd35daa12604d52002000616a76889926341507400006a150ca8cb310d008200018549846325c41602400000d756a045c26340761400006a1c44325850580000005c1468884c098b0400000d4572a04c213520000201707234442604d188000806a23908a4d09870020000d439634092c281c10800035123b08a4c09a30020100d43aec68125850382402006a2b88864b0a0b0010000d42b1a2213027241040003516b85086109a90010100d43b234442604f088080805c246a024d098b0000100b82b0a0cb214160800001704632832c851182002006a138da049a140e0800801704e440934262c100000350eab1a049614163800001a84dd8812604d182002006a1d4ec6812585148e000806a148ea049813920800401704e54092c28341000003eab58ea0498131d0c00001a855c2843084d482001007d56b2b8812604d643000806a246a024d09870020000dc591a80934268c1080002e0a35012684c582000006a1388886509a90400000fad5a35012684d507000006a148dd049c140e0840001e851e9412604d182100006a1e52c7412585118e100006a158d4049a13920820001a855c4443284d482080007d5ad635012684d543080007c25acc14c2130e0040201a852c2c52c850382100005c1ab6260964281c4200402e16d6a026109871000100b82713049a14160800001a87558982590a0b1c00000d426e260934288c100100350eab626096428a470004037165ad404c2138610402017055c4c126850582080007d72b6c4c12c852507080006a156e260934288c1041003eb95b6c4c12c853407080806a2c8d1109813520020201a8b634442604d482080006a0a91a2213026944200403516468884c09a90800100faa7110c9614580800001f55ac68884c098e4600000dea6e2a098426990001002e08d91a22130268d600040350ab8da049a14460820801a855c8812684d482080007d72b6c68125851507080006f6f8ec4093026984200402fc5daec68125851329080807baad1a22130263a0200803dd9388864b0a0e0880000d41ab468884c09e11c10000d79cdc2843084d308088005c31aa468884c09c55880100
private def guide2_12 : Nat := 0x0
private def word2_13 : Nat := 0x3532d45b2c286810000030a0d51b2e212800000030ac55092e20a800000037a65a8b65852502000005f94aa16cb0aca0008000de9b152d9614940800001854c2b092e20a80020002fc54aa16cb0aca0408000c2a06a8d9710540010001ee2e545d2c28a81000003dc99aa1a684d500040006f4a96a2d9614540810001bd40d51b2e211800200030b62a5b2c283800000030a6c54b65852302000006f5315424b88260008000fa952d45b2c29881020003eacc40c3426680000002fc9c88125854d02000007d53b6024b0b1a0008000faa735049614340800001f54ccc0c34266800200037bd43602cb0b1a0408000bf27620496151c0010001f572a0496141c0000001f54e54092c283810000037a998818684d300040006bda7220496156408100017e54c41b2c2a380020002fc8d3106cb0a8e0008100f75b1a0496141c0000201f55634092c28381000003dcad8d024b0a0e0400100bf22cc40c3026980020402fcac2d02cb0a260408000bf2a6168165851302200805fab95024b0a0e0000100faab110c96141c0800001af4598818604d300040806bd585a0596144c0810001f554c2d02cb0a7004101001aa96a649614340800001f552d4c92c28a810000037aa5a9925852502000006f558ab24b0a4a0400000f7752a8c92c2aa81020002ef94aa324b0aca0408000faad2a649614540800001afaa5a9925851502040006bea96a64961454081000185562ac92c283810000030aac559258523020000061ea96a6496144c0810001f0aa5a99258532020400061482d42cb881a0400000fabb5424c09aa0000000f7576a849813540800001c6a2d50931a12810000030ad84e126c40d0200000615029c2cd884a0400000c2a613849b105408000002e2d309c24d88435400000fad6984e126c4194a000007181561a6341500000007b8b2ac34c09aa0400000e35a158498d05408000018540b50b2e20a81000002fc696a165855502000007c2b34b50b2c2a8d50000006b5905a85971064a800001464cd50d30263810000038c81aa1a6342502000006153b5424c09a60400000fa9c9daa12604d526000000d7142d50931a03b1000003eaec68125850d02000007d5331030c099a0008000fa950b40b2c28681020002fc542d02cb0a1a0408000fab95024b0a0e0000000fabb1a0496141c0800001bd7634092c29181000003ea998818604c700040007d4a85a0596141c0810001af2a168165852902040007d6168165850d00000007d4c2d02cb0a1a0400000de985a059614340800001f550b40b2c28681000003ea598818604cd02000006a2b30b40b2c288cd000003eb5985a059614646800001f550b40b2c283810000037aa168165852302000007d4b31030c098e0400000faba616816585190e000007d5530b40b2c283a9000003dca150165854d00040007d5b8a824b0a1a0400000f7352a8092c2a681020002fc542a02cb0a9a0408000bf290a80b2c2a381020002fca42a02cb0ac60408000faa7150496141c0800001f56ad8a824b0a0e8600000fad69c54125850d46000007d4a6550618131c08100017e39a9540496151cc810001afaca854059615a43810001f550b40b2c28380020003eaa168165850700040007d5d8a824b0a0e0400000faab1a0496141c08000017e2a168165851302040006bca85a059614640810001f5ca168165850702040007d7285a0596141c0810001f55634092c2838100000350eab1a049614463800001f57558d024b0a321c00000bf14cc40c30269810200037b5950b40b2c2898d020003eae950b40b2c28c87020003eb942d02cb0a0e0408000faad0b40b2c29181020003ea9ca8125850702000007d5d5634092c28987000003ebaab1a0496141d1800001af2998818604d302040007d5d2a16816585130e040007d552a168165850b62040000b959116cb0a9a0400000f727352e961494080000035ea5b0b65858d0204000519395174b0a0e0400000d7e56445b2c2aa810200030aac68d65850702000006151b1a3596141c0800201f0aa568d6585160204000519a36346b2c289840204030aac54b65850702000006a0a86a669614580810001f0a8cb516cb0a641008100fa9b1a359614940800001f54ec46c3026a800200006a558d1acb0a1a0408000a3395174b0a0e0000000fa9b1a359614940800001854ed46430263800200035e54b516cb0a4a0408000c282d42cb884a00000001a9b1a3596143408000018540b50b2e21281000003ea5d88d8604d502000007d7336346b2c28a8d0000030a816a165c4250200000614bb5190c098e0400000c2aa65a8b6585074a000007b94aa16cb0aca0008000fa9b152d96149408000002e2a550b65854d02040006bca9542d9615940810001462e2a5d2c283810000030ae9b152d96141d28000014629e54c8604c702040007bbe2a550b6585650e040000d502d42cb880e0008000c29b152d96141c0800001af2ac54b65851502040000baa05a8597101c08100018536346b2c28381000003eaf1b1a359614543800001f529d88d8604d502040007d5e2ac68d6585150e04000616a05a859710980810001462e545d2c283810000030b71b152d96148c3800001a829da8c8604d602040006151ca5a8b65850762040006f6168165850700000006f4c2d02cb0a0e0000100de985a0596141c0800001af46168165850d02000806f4b31030d098e0400000bf569c8812585471a000005f942a02cb0a8e0008000bf230a80b2c2a3800204037aec54125850702000005f9d7150496141c08002017e6a550125854702040005f8c90a80b2c2a5810804037aa43602cb0b0e0408000dea7350496141c0800001f57d39a824b0a1a1c00000bf14ccc0c34263810200035ed150d80b2c2c687020003eaa168165850700040006bd185a0596141c0010201f57622192c283810000035eeb88864b0a0e0400100fa950b40b2c28b01020003eaed7110c96147008202017e52988165854702040007d5395024b0a0e0400000fad69ca812585070e000007d4a662061a135808100017e35a7220496151cc810001afaa168165850702040005faa30b40b2c283820204035ead8d024b0a0e0400100fabaac6812585070e000007b9e56c6812585070e000806bd52cc40c3026a81040403eb7950b40b2c28393020003eb7e46168165850e26040807bb57110c96141c1000201f535588864b0a0e1c00000f76a598818604c704400805ddd2a16816585130e040007d4d5ab88864b0a701c10100
private def guide2_13 : Nat := 0x2000000000000000000020012000010000000000011004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000200000002000080000000000000000000000000000000000000124000040024000000000080000000000000000880200000
private def word2_14 : Nat := 0xd5309c24d884a0400000c2aa1a849b10540800001465435092e20a810000037a2d50931a11800000037ac55092e209800000030a85aa126343102000007b9391024b0a9a0400000faab1a0496143408000017e6620e16158c0000001f57620498131c0000001bd5634092c29181000003eaa3b6024b0b380408000bf27540496158c00100017e4e2a092c29181000002fc99541a604c700040005f947540496159808100017e4ec4092c2a380020003ea9ca8125850702000006f5391024d09a60008000bf54e44092c2a390020002fc9988385854700040007d558d024b0a0e0400000dea7620498134c0010001f5aac68125850720040005dd331070b0ac60008000fab95024b0a0e0000000d7a7110c96148c0800001af4ec40930269800200035eab88864b0a620410000bf29533198159408000017e51b3a1302aa810000035eb568c85855502000005193a8e84c09c60400000d7a8d1b09813c40800001ee51b221302a681000003dcac64425854d02000005f93a8884c09c60400000faba8884c098e0000000bf28d11098138c0800001ee6ea621302a681000003eb8a76b1098163588000017e4ea621302b181000002fd8a7531098158d28000017e4ea621302a381000002fd8a7531098158c6800001f58d11098131c0000001eeaea2213026381000002fd634442604d302000005f946c884c0a8e0400000fae69da442604c762000005f956c884c0aa60400000bf52a36442605531a000005f94ac884b0a8e0400000fae69da442604c762000005f958c884b0aa60400000bf32ac6442585531a000006bd468884c09c60400000f727511098131c0800001f5353a8884c09c61c00000d7a7511098134c0800001f575468884c09a68c00000bf2972749614940800001eeca951985855540040007d52971749614548010001855622e92c291810000030a9588ba4b0a4640080001aaa119498d09408000003568d09c2cd884ac400000a35a119498d054080000185d550cca4b882ac400000bf21519498d08c0800001bd4c231936209810000006a5aa119498d0c438000017e6ac64525851c02040005f93888a4b0a460400000faa7511498131c0010001f5a9c44525850740040007d558d0a4b0a1a0400000fae2ac68525850d62000006bd52d030b0aca0400000faa7621498131c0800001bd6558d0a4b0a463400000fa94ca80c2c2ae01020002fd532a030b0a8e8008000bf665c541a585234a000007b8a6550698135808100017e55a6540616158ce0100017e4ca80c2c2a380020003eadc44525850702000007d6a7111496141c8010001ee5a968185855602040007d755632292c283b1000003ea93b08a4c098e0480000bf26558c8a4b0a267008000d7a94b40c2c2b281040003ea9c44525850702000007d4b4e22292c291870000037aa3a88a4c09a60410000f71ed3888a4b0a641c08000f72b22649615540800001ee52d4c92c28a810000035ea5a9925852502000007d6a96c649616542010001af562ac92c292810000028d54aa324b0ac61008000a32d2a6496141c080000146aac8992585530804000519695324b0a0e0400000c2d52d4c92c2898402000350ac55925852602000007c2a96a649614c82010001855433293620a810000030ae86a125c41502000000d5846325c407000000061e8b5424c684a0400000c2b613849b10540800001c5cd315c24e882a9400000a32053859b10940800000354c270936203810000030aea613849b10943800000351519498d01c000000187b42b0931a0a810000006a836a126c40702000006bd56d424c0aaa0400000c2baa86a126c4150e000000d50ad424b880e0400000f72b9a849615540800001857550d424b882a1c00000e3216a8498d0980800001854c23192e20b010000006a8e16a8498d01d88000017e4e52192c283810000037a9c8452684c700040005f947210c96151c08400017e7634092c283810000037a9d8452604c700040007d5ab1a0496141c2010001f57110c96141c0000001f54e22192c293010000035e9d4442604c700040006bd57110c96149408200017ea5a0616151c00000017e5634092c28381000002fc9d88125854702000005f9391024d098e0400000bf569c8812585471a000005f952d030b0a8e0400000bf27620498131c0800001bdcd58d024b0a0e3400000f72a5a061615980800001af4ec4093026381000003eaabb1a0496141d18000017e4ea8092c2a380020002fcdc54125850702000005f9c7540496151c0840001bd51db0125858702100006f6b4e6a092c283a50000037aa393024d098e0420000de9cd3b6024b0b0e7008000d7acea8092c2b281040002ee9c54125850702000007d6b4e2a092c283a3000002fc632a834c098e0410000f76ed3aa024b0acc1c08000bba6540616151c0010001af6e22192c283810000035eeb88864b0a2a0410000bf2cec4092c2a381040002ee9ca8125850702000007d6b4e54092c283870000035eab91024d09aa0410000f76ed391024b0aac1c08000bf294b40c2c2a3810400035eac68125850702000007d5d5634092c283870000035eabb1024c09aa0410000fadcd58d024b0a2c1c08000bbf54b40c2c2a382020003dd9c44325850704000005dcd4e22192c29187000003dcb3a8884c098e4010000d79ab388864b0a621c10000
private def guide2_14 : Nat := 0x0
private def word2_15 : Nat := 0x37b6346b2c29280000002fca550e65856500040005f958d1acb0a2a0008000c2d8d1acb0a460000000d7ab1a359614c40010001ee7220c9615340000001f550d80b2c2c680020003eae52192c28380000002fc9c84325855300040005fad8c8a4b0a260000100bf285a0596144c0010001f586168165850700400807d6c44325850700000006bd42d02cb0a260008000d7dae22192c298800404030a2d50931a12800000030b584e126c41540000006168561263415000000061682d42cb882a4000000c2b76a8498131c8000001bdc2d50931a1190000003eaa168165850d00040006f6c68125852300000007d542d02cb0a0e0008000bf285a0596148c0010001f5b1a049614340000001f5b0b40b2c28c84000003eb6168165851504000007d542d02cb0a0e8000000f72754049615340010001f5ae2a092c283a0000003dcd4aa024b0aaa0808000bf54ea8092c2a3a0020003eb634092c283800000037aa568125851300040005f958d024b0a260008000fadb1a049614541000001f5aa168165850720040007d6a85a0596141c8010001f5b634092c283820000037b6c68125852304000005faa85a0596144c1010001afaa168165853104040007d558d1acb0a2a0008000fad8d1acb0a4a0000000d7a96a2d9614940010001f596a2d9614540000001f536346b2c28a840000030a65a8b65852308000007b94aa16cb0aaa0008000c29b152d96148c2000001462a550b6585630804000616c54b65850700000006bd58a96cb0a2a0008000c29b1a3596141c2000001462ac68d65851308040007d758a96cb0a4a0800000fae52d45b2c29a020200037b2b4092c28380000002fd6c68125850700000805f9b91024b0a8e1000000bf57150496141c00002017e52a8092c2a380020002fd23aa024b0a8e0020100deb7350496141c2000001bd69db0125858708040007d6c44325850700000006beb88864b0a0e0000100f72855059614580010001afb5c44325851500080806f5b95024b0a0e0800000d7b4e44092c2aa820200037b6c68125850704000005fadb1a0496141c1000201afaa168165851504040005fac30b40b2c28982080403ddac44325850704000007bb485a0596141c1100001eeca388864b0a0e0882000
private def guide2_15 : Nat := 0x10000000000090020000000800008000000000000000000000000000000000000200000000000000000000001240000900000020000000000080000
private def word2_16 : Nat := 0x5c2e56324b11230400000d412ac66b222c20800001b8aad8c964448c100000350a2b6325911434008000d4156c649622468000001b8b72b1925889182400007d6a56c649622c40500001f0aad8c96445841000003ea95b192c88b120000007d6caa564b222c40500001f5295b192c88b140400006a2270134868580000006a244e02690d0b0008000b8529c06421a86001000170b13809a4342c1000002e04a7019086a182000005c2aae02610d0b0400000b85aab80984342c1400003715570130869182000005c2d89c04d21a160900001a8b4a7019086b090040006a2270134869180000006e242e834c0d230008000d4529c06421ac20010001b8b13a0930348c1000003504a7019086b082000006e2a8e82610d230400000b828a3a0984350d00200035095701308691a0000006a3789d04981a460900001f534a7019086b802400005c1a31830c0d230400000bf5b4c60c3034a80820002e0ea31830c0d238008000d43523049a1a460800001a829d51824c0d235400000faa76a8c12606b10b000005c1432306d21a168010001a8a9a9182690d235400000d454e29182690d613408000b8148c60c30348c1200002fc8d46306181a548c00001a8c9daa304981a466900001f566a46306181a650d00001a865380c843584100000350d29582610d430480000fae754ac13086b107000005c1d29c06421ac20900001a829aae02610d23c400000fae76c55824c0d620e80000b82a694e03210d61a480000bf489c20505a1600100014691306010b4a40020003512260c0216b400040005c0daa336181a462010001856aa8c80216b082100005f9a52320505a460840000354cc52320505ad02c1000170d508c882169520020007d51b6a8cd8606950b400006bda50330405ac2084000146d540cc10169520800005fab52260c021691e8040006bd57540cc1016b0aa800006a2264426068580000006a1c88b11b80a162010001702d1624b0142c1000003515188b11b80a16a800001a82942c46e828582100005c2d68c0e460a462010001a8b5a3039182b088040006a0b46072305290400000fae35a30391829507000007d51ad181c8c14aa1800003505266871c05230420000de9aa981b8c14a90010002e0528c88e305230420000d42acb50872b05291c08000fafd4a8c88e305680e08000d42aca70871c05291c08000fae54ea9c21c7014a8e430002fc9d2a32238c14994820002e1f588b50872b052338a8000fad2d181c8c15a02020003ea5d29c21c7014b21820003509d2a32238c15856020003ebcd3ab46072305680e98000
private def guide2_16 : Nat := 0x50000001101000024000000008000000000000000008880880200000520a186604014330000030110100002110c4333024250140c3330210000a06604010106042210840000
private def word2_17 : Nat := 0xb8350864b11230000000d4551824c0d610000000b829182690d230000000d42b1824c0d230000000d45aa304981a160100001a8b5460930350c020000350948c134868580400006a1652304d21a168200001a84ac60930348c0200002e19551824c0d234020000d4252b04c21a860100001a84a5609843584020000350f455824c0d610480000d435538098435850400002e0942ec3086a1a0000005c3445d8690d234000000d43899b0981ac28000001707133613035850000002e11322130348c000000351132213035840000002fda22c434869501000005c1d4588610d238000000d4550b10c21a168000001a845a8588610d615400000b8650b10c21a468000001f5af44588690d684600000b8550b10c21a868000001a8ca16218435850000002fc9d89910981a4d8400001706aa8588610d61c400000
private def guide2_17 : Nat := 0x91430ccc0800a066000006022020000100301000091430cc080286600000602202000018
private def word2_18 : Nat := 0x1bda9d84981a9400000017e6ab3293035281000003dc8bb0d3034a800000037aea76126069502000007d5d4ec24c0d620400000deab5c24c0d2a0000000deb56b84981a540800001bd56b84981a5400000017ed957093034a900000037a95ae126069520000006f6a76126069500000006a02ae12446b100000006f55ae126069500000007d5ab5c24c0d620400000deab5c24c0d2a0000000deba9d84981a548000001f54ad7093035890000003eb538092c44680000003ead370126888d02000006f5170165889500000005f9d4e024b112a0400000d7d45c059622640800001f589c049a1a540000001bd89c049a1a940000001f54dc049a225400000017e69b80934452810000037a8b80c3434a800000037ae270126869502000007d5a2e030d0d700400000fac89c049a1a5400100017e9138093435280020003eb538093434a80000003eae270126869502000005f9c4e024d0d4a0400000fac55c049c1a5400100017e7157012706ac02040006bea2e030d0d2a0008000fabd138093434681200002eeea2e030d0d620440000bf4aa304981a5400100017e9546093034a800200037aa46093434a80000002fcea8c126069502000005f9d51824c0d2a0400000dec523049a1a540010001f56948c126868d02400005f9231830c0d2a0080000bf69546093034a90020002fcd231830c0d320480000bf48ab04981a4c0010001af95460930358800200037aa46093434980000002fce2ac126069302000006bdd51824c0d620400000dec523049a1a4c00100017e6948c12686a302400005f9231830c0d260080000bf3d156093034981200002fcd231830c0d328080000deba9d32181a9408000017e6a3a6538352810000035ee274ca6069502000007d5d4e990c0d620400000bf38ab32981a540800001af6a56653434a81000002fda2acca6069520000006f52b5990c0d2a4000000bf38ab32981a540800001f5753a643035881000003ead4acca686b402000005fb455994c0d2a4000000faa56b32181ac48000001f57152213034681000003ead4a4426868d02000006f55a4426069500000005f9c54884c0d2a0400000d7b8a910981a640800001f5a9910981a540000001f57132213034a81000002fce26442606a502000007d5464426869500000005f9a8c884d0d4a0400000deaac884c0d2a0000000bf389910981a540800001f57132213035c01000003eb132213034680000003dd6264426068d02000007baa8c884d0d1a0400000bf589910981a540800001afb132213034c81000003eae264426069502000005f9c4c884c0d4a0400000faba9910981a540800001f54ec4c884c0d2a8600000deeae26442606a532000007d5a8c884d0d2a0400000deaad46442686a532000006f5aac884c0d2a0400000defae264426069532000007d517132213034ca50000037b132213034a800000037b132213034a80000002fd6264426069502000005fac4c884c0d2a0400000d7d519109a1a5408000017ed132213034a90000002fda264426069920000005f9c54884c0d2a0400000bf38a910981a540800001bd6ad2213034a810000037b5e8a910981a548c00001bdf5c54884c0d2a6400000deb529109a1a540800001bd55a94884d0d2a6400000deb56910981a5480000017e66c54884c0d325400000bf3d62a4426069532000005f9c4c884c0d260400000d7b89910981ac408000017e75322130349810000037b4b89910981a4ca800001f535c4c884c0d621c00000deb519109a1a4c0800001f535a8c884d0d621c00000deb55910981a4c80000017e7ac4c884c0d2a4c00000d7bd626442606b132000005ddc4e1b4d0d4a0400000faba9c361a1a9408000017e55570d8706a508040005ddd519b0c0d2a0400000bbbaa336181a540800001775148cda686b108040007d5daa336181a540900001af7156653034a81000003eaea74c8606b402000007c1452b329a1ac82010001af762acca6069502400006f5a56b32181a550100001a809980911a540000001f57533293034a8100000350c26602446a502000007d5aacca4c0d2a0400000faa2d56652606a52a000007d6a76126069500000007d6a76126069500000005faaacca4c0d680400000d7bcab84981a540800001af68d70d3034a810000035ed5ae126069502000007d4a6ad7093034a950000037a55ae126069520000005f8a7957093034a950000035eea76126069502000007d5d4ec24c0d680400000d7b56b84981a540800001f57f2b5c24c0d2a8c00000de956b84981a5480000018529d4ec24c0d265400000fa94d5ae12606b12a000007ba1701a6869500000007d5170165888d00000007bad2e02cb112a0400000f7545c0596223408000017e70b80d34343810000035ed17018686a502000007ba44c884c0d2a0008000f7489910981a340010001eeb132213034a81000003dd6264426068d02000007d4c89910981a1c20100017e3226442606a308040005f9a8c884d0d0e0400000ded2e26442606872a000007d4d7132213035287000003ead28c884d0d0e0420000d7e3628c884d0d4a3808000d7c89910981a540010001af9132213034a800200035f6264426069502000006bec4c884c0d2a0400000d7d4a32213434981080002fcad31830c0d261008000bf2a8c60c30349840200035ed48c126869502000007d557546093034a87000003eaabaa304981a543800001bd6948c126869302100006bf2b148c12686951c040005fb546306181a5480100017e29caa304981a58a810001afb2264426069504040007d6d46306181ad01010001f56a32213434b01000003eaee89910981a1c9800001f54f44c884c0d0ec400000d7baa32213434a81040003eb738a32213434b23020002fd5231830c0d261080000fabbac4c884c0d0e4c80000faa76c4c884c0d0ee080000
private def guide2_18 : Nat := 0x6198186600006600001800000061998198666001866000066600006600000600000001998661998199866199800186600198666001986660000186600000066600000198000000180000000000
private def word2_19 : Nat := 0x3ea9194186068d20000006f6a7418606a500000007d6a6e830c152a8000000dea2e830c0d2a0000000faaa5d06181a5480000017e48ba0c30352900000037b5380c3435280000003eb9564586069540000006f5170186869500000007d552e030d0d2a4000000bf245c061a1a9480000017eaa306181a540000001f54ac60c3034a90000002fc8c60c3034a80000002fca98c186069520000005f9231830c0d2a4000000bf551830c0d260000000d7d51830c0d620000000deab1830c0d260000000bf256306181a8c80000017e46306181a4c00000017e54c60c30349900000035e918c18606b120000005f92b19b0c0d4a4000000bf6aa336181a548000001afd5466c3035890000003ebaa64586069540000005fb2aab22c30352b0800002fd5322c3034a80000003ea9564586069520000007b8d508b0c0d680400000deb55584586069561000006f5ab08b0c0d2a4000000bf336a84586069523000005f9d318b0c0d2c0400000bf6a9916181a4d0000001f56ab22c3034390000002ee8e55916181ac4b000001bd6ab22c3034990000002fc99a9916181a4da000001af6754c8b0c0d625800000
private def guide2_19 : Nat := 0x18060000060619980600066600019800018000000018
private def word2_20 : Nat := 0x2eeab3293035880000002fd533293034a800000035f533293035880000002fd132293035280000002fd146452686b400040005faa84526069500000007d52908a4d0d2a0080000bf6aa114981a5401000017e89914981a4c0000001af89914981ac400000017e4a32293435180200002fda264526069300400006bf44c8a4c0d620080000
private def guide2_20 : Nat := 0x6018000018186600019800018000000198
private def word2_21 : Nat := 0x6f6a8cd6c88a500000006f55ccd6c889500000006f558cd6c88a500000006f558cd6c889500000006f6a8cd6c889500000007d6a8cd6c88b100000006f533442c8a8d00000006f533442c8aa500000007d533442c8a8d00000007d623442c8a8d00000007d533442c8aa900000006f6a2c52c88a500000005faaa58a59114a0400000bf554b14b2229408000017eb516296444a81000003dd6a2c52c88b802000007d6a2c52c888d00000005faa660a59111a0400000bbd54b14b222c408000017eb516296444a81000002ef6a2c52c889902000007d552c52c888700000007d6a2c52c888700000006f6a2c52c88a300000005faa660a5911260400000bf54cc14b2228c080000177aa96296445881000002fd6a2c52c889302000007bad458a5911700400000fa951d2d9114a0000000d7d5a3a4b222940800001f008ba0b362540000001eea999596444a810000035f7232b2c88950200000617232b2c888700000007d4a8e96c88a500000006bea665659114a0400000d7dc8cacb222540800001f5a999596445a010000037b5460964443800000037a5460b64443800000037b518196444380000002fd2a3032c888700040005fa5460659110e0008000bf54cc0cb2221c0800001f53133032c888708040006bea660659112a0400000bf55518196444981080003eb5181964443800000035f533032c888702000007d6a660659112c0400000d7db518196444a81040003eb6266065911380808000
private def guide2_21 : Nat := 0x100000000000000000000000000000004c0c330000cc0000c00000010cc091430cc080286600000180220200000
private def word2_22 : Nat := 0x17e2a306b2228c0000001af2ec06b2229400000017eca306b2224c0000001af2a306b222c40000001eeca33ab222c400000017e2a31ab2228c0000001772998356445901000003dd722c6ac888720000005fa9518d5911464000000
private def guide2_22 : Nat := 0x280a0a00000000060180600000018

private theorem shape2 : profileOK (outerLines 2) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame2 : frameOK (outerLines 2) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry2 : rules2.all (fun rs => rs.all (ruleOK (outerLines 2))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq2 : walk rules2 6 (root (outerLines 2)) = jobs2 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_0 : verifyJob rules2 jobs2[0]! guide2_0 word2_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_1 : verifyJob rules2 jobs2[1]! guide2_1 word2_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_2 : verifyJob rules2 jobs2[2]! guide2_2 word2_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_3 : verifyJob rules2 jobs2[3]! guide2_3 word2_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_4 : verifyJob rules2 jobs2[4]! guide2_4 word2_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_5 : verifyJob rules2 jobs2[5]! guide2_5 word2_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_6 : verifyJob rules2 jobs2[6]! guide2_6 word2_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_7 : verifyJob rules2 jobs2[7]! guide2_7 word2_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_8 : verifyJob rules2 jobs2[8]! guide2_8 word2_8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_9 : verifyJob rules2 jobs2[9]! guide2_9 word2_9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_10 : verifyJob rules2 jobs2[10]! guide2_10 word2_10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_11 : verifyJob rules2 jobs2[11]! guide2_11 word2_11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_12 : verifyJob rules2 jobs2[12]! guide2_12 word2_12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_13 : verifyJob rules2 jobs2[13]! guide2_13 word2_13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_14 : verifyJob rules2 jobs2[14]! guide2_14 word2_14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_15 : verifyJob rules2 jobs2[15]! guide2_15 word2_15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_16 : verifyJob rules2 jobs2[16]! guide2_16 word2_16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_17 : verifyJob rules2 jobs2[17]! guide2_17 word2_17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_18 : verifyJob rules2 jobs2[18]! guide2_18 word2_18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_19 : verifyJob rules2 jobs2[19]! guide2_19 word2_19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_20 : verifyJob rules2 jobs2[20]! guide2_20 word2_20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_21 : verifyJob rules2 jobs2[21]! guide2_21 word2_21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok2_22 : verifyJob rules2 jobs2[22]! guide2_22 word2_22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified2 : ∀ s ∈ jobs2, ∃ g w, verifyJob rules2 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 23 at hj
  interval_cases j
  · exact ⟨guide2_0, word2_0, ok2_0⟩
  · exact ⟨guide2_1, word2_1, ok2_1⟩
  · exact ⟨guide2_2, word2_2, ok2_2⟩
  · exact ⟨guide2_3, word2_3, ok2_3⟩
  · exact ⟨guide2_4, word2_4, ok2_4⟩
  · exact ⟨guide2_5, word2_5, ok2_5⟩
  · exact ⟨guide2_6, word2_6, ok2_6⟩
  · exact ⟨guide2_7, word2_7, ok2_7⟩
  · exact ⟨guide2_8, word2_8, ok2_8⟩
  · exact ⟨guide2_9, word2_9, ok2_9⟩
  · exact ⟨guide2_10, word2_10, ok2_10⟩
  · exact ⟨guide2_11, word2_11, ok2_11⟩
  · exact ⟨guide2_12, word2_12, ok2_12⟩
  · exact ⟨guide2_13, word2_13, ok2_13⟩
  · exact ⟨guide2_14, word2_14, ok2_14⟩
  · exact ⟨guide2_15, word2_15, ok2_15⟩
  · exact ⟨guide2_16, word2_16, ok2_16⟩
  · exact ⟨guide2_17, word2_17, ok2_17⟩
  · exact ⟨guide2_18, word2_18, ok2_18⟩
  · exact ⟨guide2_19, word2_19, ok2_19⟩
  · exact ⟨guide2_20, word2_20, ok2_20⟩
  · exact ⟨guide2_21, word2_21, ok2_21⟩
  · exact ⟨guide2_22, word2_22, ok2_22⟩

private theorem prove2 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 2) f) → ∃ colors, checkColors (blocks (outerLines 2) f) colors = true :=
  verified_profile shape2 frame2 symmetry2 jobEq2 verified2 f

private def r3_1 : Rule := ⟨0xab9876543210, [0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9]⟩
private def r3_2 : Rule := ⟨0xb9a876543210, [0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10]⟩
private def r3_3 : Rule := ⟨0x9ba876543210, [0, 1, 3, 4, 2, 6, 7, 5, 9, 10, 8]⟩
private def r3_4 : Rule := ⟨0xa9b876543210, [0, 1, 4, 2, 3, 7, 5, 6, 10, 8, 9]⟩
private def r3_5 : Rule := ⟨0x9ab876543210, [0, 1, 4, 3, 2, 7, 6, 5, 10, 9, 8]⟩
private def r3_6 : Rule := ⟨0xba9786543210, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]⟩
private def r3_7 : Rule := ⟨0xab9786543210, [0, 1, 2, 4, 3, 8, 10, 9, 5, 7, 6]⟩
private def r3_8 : Rule := ⟨0xb9a786543210, [0, 1, 3, 2, 4, 9, 8, 10, 6, 5, 7]⟩
private def r3_9 : Rule := ⟨0x9ba786543210, [0, 1, 3, 4, 2, 9, 10, 8, 6, 7, 5]⟩
private def r3_10 : Rule := ⟨0xa9b786543210, [0, 1, 4, 2, 3, 10, 8, 9, 7, 5, 6]⟩
private def r3_11 : Rule := ⟨0x9ab786543210, [0, 1, 4, 3, 2, 10, 9, 8, 7, 6, 5]⟩
private def r3_12 : Rule := ⟨0xba9867543210, [0, 1, 5, 6, 7, 2, 3, 4, 8, 9, 10]⟩
private def r3_13 : Rule := ⟨0xab9867543210, [0, 1, 5, 7, 6, 2, 4, 3, 8, 10, 9]⟩
private def r3_14 : Rule := ⟨0xb9a867543210, [0, 1, 6, 5, 7, 3, 2, 4, 9, 8, 10]⟩
private def r3_15 : Rule := ⟨0x9ba867543210, [0, 1, 6, 7, 5, 3, 4, 2, 9, 10, 8]⟩
private def r3_16 : Rule := ⟨0xa9b867543210, [0, 1, 7, 5, 6, 4, 2, 3, 10, 8, 9]⟩
private def r3_17 : Rule := ⟨0x9ab867543210, [0, 1, 7, 6, 5, 4, 3, 2, 10, 9, 8]⟩
private def r3_18 : Rule := ⟨0xba9687543210, [0, 1, 5, 6, 7, 8, 9, 10, 2, 3, 4]⟩
private def r3_19 : Rule := ⟨0xab9687543210, [0, 1, 5, 7, 6, 8, 10, 9, 2, 4, 3]⟩
private def r3_20 : Rule := ⟨0xb9a687543210, [0, 1, 6, 5, 7, 9, 8, 10, 3, 2, 4]⟩
private def r3_21 : Rule := ⟨0x9ba687543210, [0, 1, 6, 7, 5, 9, 10, 8, 3, 4, 2]⟩
private def r3_22 : Rule := ⟨0xa9b687543210, [0, 1, 7, 5, 6, 10, 8, 9, 4, 2, 3]⟩
private def r3_23 : Rule := ⟨0x9ab687543210, [0, 1, 7, 6, 5, 10, 9, 8, 4, 3, 2]⟩
private def r3_24 : Rule := ⟨0xba9768543210, [0, 1, 8, 9, 10, 2, 3, 4, 5, 6, 7]⟩
private def r3_25 : Rule := ⟨0xab9768543210, [0, 1, 8, 10, 9, 2, 4, 3, 5, 7, 6]⟩
private def r3_26 : Rule := ⟨0xb9a768543210, [0, 1, 9, 8, 10, 3, 2, 4, 6, 5, 7]⟩
private def r3_27 : Rule := ⟨0x9ba768543210, [0, 1, 9, 10, 8, 3, 4, 2, 6, 7, 5]⟩
private def r3_28 : Rule := ⟨0xa9b768543210, [0, 1, 10, 8, 9, 4, 2, 3, 7, 5, 6]⟩
private def r3_29 : Rule := ⟨0x9ab768543210, [0, 1, 10, 9, 8, 4, 3, 2, 7, 6, 5]⟩
private def r3_30 : Rule := ⟨0xba9678543210, [0, 1, 8, 9, 10, 5, 6, 7, 2, 3, 4]⟩
private def r3_31 : Rule := ⟨0xab9678543210, [0, 1, 8, 10, 9, 5, 7, 6, 2, 4, 3]⟩
private def r3_32 : Rule := ⟨0xb9a678543210, [0, 1, 9, 8, 10, 6, 5, 7, 3, 2, 4]⟩
private def r3_33 : Rule := ⟨0x9ba678543210, [0, 1, 9, 10, 8, 6, 7, 5, 3, 4, 2]⟩
private def r3_34 : Rule := ⟨0xa9b678543210, [0, 1, 10, 8, 9, 7, 5, 6, 4, 2, 3]⟩
private def r3_35 : Rule := ⟨0x9ab678543210, [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 2]⟩
private def r3_36 : Rule := ⟨0x876ba9543210, [1, 0, 2, 5, 8, 3, 6, 9, 4, 7, 10]⟩
private def r3_37 : Rule := ⟨0x786ba9543210, [1, 0, 2, 8, 5, 3, 9, 6, 4, 10, 7]⟩
private def r3_38 : Rule := ⟨0x867ba9543210, [1, 0, 5, 2, 8, 6, 3, 9, 7, 4, 10]⟩
private def r3_39 : Rule := ⟨0x687ba9543210, [1, 0, 5, 8, 2, 6, 9, 3, 7, 10, 4]⟩
private def r3_40 : Rule := ⟨0x768ba9543210, [1, 0, 8, 2, 5, 9, 3, 6, 10, 4, 7]⟩
private def r3_41 : Rule := ⟨0x678ba9543210, [1, 0, 8, 5, 2, 9, 6, 3, 10, 7, 4]⟩
private def r3_42 : Rule := ⟨0x876ab9543210, [1, 0, 2, 5, 8, 4, 7, 10, 3, 6, 9]⟩
private def r3_43 : Rule := ⟨0x786ab9543210, [1, 0, 2, 8, 5, 4, 10, 7, 3, 9, 6]⟩
private def r3_44 : Rule := ⟨0x867ab9543210, [1, 0, 5, 2, 8, 7, 4, 10, 6, 3, 9]⟩
private def r3_45 : Rule := ⟨0x687ab9543210, [1, 0, 5, 8, 2, 7, 10, 4, 6, 9, 3]⟩
private def r3_46 : Rule := ⟨0x768ab9543210, [1, 0, 8, 2, 5, 10, 4, 7, 9, 3, 6]⟩
private def r3_47 : Rule := ⟨0x678ab9543210, [1, 0, 8, 5, 2, 10, 7, 4, 9, 6, 3]⟩
private def r3_48 : Rule := ⟨0x876b9a543210, [1, 0, 3, 6, 9, 2, 5, 8, 4, 7, 10]⟩
private def r3_49 : Rule := ⟨0x786b9a543210, [1, 0, 3, 9, 6, 2, 8, 5, 4, 10, 7]⟩
private def r3_50 : Rule := ⟨0x867b9a543210, [1, 0, 6, 3, 9, 5, 2, 8, 7, 4, 10]⟩
private def r3_51 : Rule := ⟨0x687b9a543210, [1, 0, 6, 9, 3, 5, 8, 2, 7, 10, 4]⟩
private def r3_52 : Rule := ⟨0x768b9a543210, [1, 0, 9, 3, 6, 8, 2, 5, 10, 4, 7]⟩
private def r3_53 : Rule := ⟨0x678b9a543210, [1, 0, 9, 6, 3, 8, 5, 2, 10, 7, 4]⟩
private def r3_54 : Rule := ⟨0x8769ba543210, [1, 0, 3, 6, 9, 4, 7, 10, 2, 5, 8]⟩
private def r3_55 : Rule := ⟨0x7869ba543210, [1, 0, 3, 9, 6, 4, 10, 7, 2, 8, 5]⟩
private def r3_56 : Rule := ⟨0x8679ba543210, [1, 0, 6, 3, 9, 7, 4, 10, 5, 2, 8]⟩
private def r3_57 : Rule := ⟨0x6879ba543210, [1, 0, 6, 9, 3, 7, 10, 4, 5, 8, 2]⟩
private def r3_58 : Rule := ⟨0x7689ba543210, [1, 0, 9, 3, 6, 10, 4, 7, 8, 2, 5]⟩
private def r3_59 : Rule := ⟨0x6789ba543210, [1, 0, 9, 6, 3, 10, 7, 4, 8, 5, 2]⟩
private def r3_60 : Rule := ⟨0x876a9b543210, [1, 0, 4, 7, 10, 2, 5, 8, 3, 6, 9]⟩
private def r3_61 : Rule := ⟨0x786a9b543210, [1, 0, 4, 10, 7, 2, 8, 5, 3, 9, 6]⟩
private def r3_62 : Rule := ⟨0x867a9b543210, [1, 0, 7, 4, 10, 5, 2, 8, 6, 3, 9]⟩
private def r3_63 : Rule := ⟨0x687a9b543210, [1, 0, 7, 10, 4, 5, 8, 2, 6, 9, 3]⟩
private def r3_64 : Rule := ⟨0x768a9b543210, [1, 0, 10, 4, 7, 8, 2, 5, 9, 3, 6]⟩
private def r3_65 : Rule := ⟨0x678a9b543210, [1, 0, 10, 7, 4, 8, 5, 2, 9, 6, 3]⟩
private def r3_66 : Rule := ⟨0x8769ab543210, [1, 0, 4, 7, 10, 3, 6, 9, 2, 5, 8]⟩
private def r3_67 : Rule := ⟨0x7869ab543210, [1, 0, 4, 10, 7, 3, 9, 6, 2, 8, 5]⟩
private def r3_68 : Rule := ⟨0x8679ab543210, [1, 0, 7, 4, 10, 6, 3, 9, 5, 2, 8]⟩
private def r3_69 : Rule := ⟨0x6879ab543210, [1, 0, 7, 10, 4, 6, 9, 3, 5, 8, 2]⟩
private def r3_70 : Rule := ⟨0x7689ab543210, [1, 0, 10, 4, 7, 9, 3, 6, 8, 2, 5]⟩
private def r3_71 : Rule := ⟨0x6789ab543210, [1, 0, 10, 7, 4, 9, 6, 3, 8, 5, 2]⟩
private def rules3 : SplitRules := [
  [],
  [],
  [r3_36],
  [r3_36],
  [r3_2],
  [r3_1, r3_2, r3_3, r3_4, r3_5],
  [r3_1],
  [r3_2],
  [r3_1, r3_2, r3_3, r3_4, r3_5, r3_12, r3_13, r3_14, r3_15, r3_16, r3_17],
  [r3_1, r3_12, r3_13],
  [r3_2, r3_12, r3_14, r3_36, r3_38, r3_48, r3_50],
  [r3_1, r3_2, r3_3, r3_4, r3_5, r3_6, r3_7, r3_8, r3_9, r3_10, r3_11, r3_12, r3_13, r3_14, r3_15, r3_16, r3_17, r3_18, r3_19, r3_20, r3_21, r3_22, r3_23, r3_24, r3_25, r3_26, r3_27, r3_28, r3_29, r3_30, r3_31, r3_32, r3_33, r3_34, r3_35, r3_36, r3_37, r3_38, r3_39, r3_40, r3_41, r3_42, r3_43, r3_44, r3_45, r3_46, r3_47, r3_48, r3_49, r3_50, r3_51, r3_52, r3_53, r3_54, r3_55, r3_56, r3_57, r3_58, r3_59, r3_60, r3_61, r3_62, r3_63, r3_64, r3_65, r3_66, r3_67, r3_68, r3_69, r3_70, r3_71]
]

private def jobs3 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [1152, 2176, 768, 1280, 2304], [640, 2112, 1088, 576, 3616, 480], 10, 2, 4064⟩,
  ⟨[0, 0, 0, 0, 0, 1], [1152, 2176, 768, 1280, 2304], [641, 2112, 1088, 576, 3616, 480], 12, 3, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 0], [1152, 2176, 768, 1280, 2304], [640, 2113, 1088, 576, 3616, 480], 12, 3, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 1], [1152, 2176, 768, 1280, 2304], [641, 2113, 1088, 576, 3616, 480], 14, 4, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 2], [1152, 2176, 768, 1280, 2304], [642, 2113, 1088, 576, 3616, 480], 14, 4, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 0], [1152, 2176, 768, 1280, 2304], [640, 2114, 1089, 576, 3616, 480], 14, 4, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 1], [1152, 2176, 768, 1280, 2304], [641, 2114, 1089, 576, 3616, 480], 16, 5, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 3], [1152, 2176, 768, 1280, 2304], [644, 2114, 1089, 576, 3616, 480], 16, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 0], [1152, 2176, 768, 1280, 2304], [640, 2116, 1090, 577, 3616, 480], 16, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 2], [1152, 2176, 768, 1280, 2304], [642, 2116, 1090, 577, 3616, 480], 18, 6, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 4], [1152, 2176, 768, 1280, 2304], [648, 2116, 1090, 577, 3616, 480], 18, 6, 4064⟩
]

private def word3_0 : Nat := 0x5c544c94d950130204002bbaa5384a88ba03930200051aa8d42548530c410102085c5445b44b501302041001aeaa145b44b50432608080faea8a2da25a80393020007d7556145b44b5007864c0001ade8c51b523441346080801ad45a32226260982020410bae36264a6ca80993020010b9e2a770951174130e4c000c2aa614d32ca81a010404151b3a6388a30c4c612c040821be74b85a84b54232c04080c2bcb42e96a92d40ca18702028d719616916d1818930804151b57717214a12a3184e1304046bf5b0b2d22da30232c4c0801a9aae34b8d28da84430ee0980d46a6465a45b460e01c2020346d5dc632a42942c612c4c084
private def guide3_0 : Nat := 0xaaa0201000200f07809010103c0802010800870042aa80210a802150140702aa802042aa00854000
private def word3_1 : Nat := 0x1a98d12d22e026040000435d4b44b48b81193000000b8a5096a174130208000
private def guide3_1 : Nat := 0xa8842081c0e001400e04008040202c16010080b058040580c160b00108
private def word3_2 : Nat := 0x2e4e225a45d04c08000046aa36896917013020010117270a2e28682604000023565b28baa980982000408b8c71171174130200080fafa6c45c45e01c9800002fda98e22e22e80e4c001002e52165a50d04c08100006ad1a59695301304040801718d42d2868260400101eeccc4cb4a1a0393000000d6b46a65a54c04c38002006a8b2d52d530150204100f76e546594a3a039302000615170d50d50b0c420104046ab52dd54b4cc05918100068dab2e15214a16309c020808d4c6d12d22e02604101002e29c25a45d04c0810002fda94e12d22e80e4c080014631b44b48b81881040400d7ea9b44b48b8119a020400b8a661694341302040001ad6552cb4a980987020000b9666165a50d04d1810003eb5a54d2cb4a980587620000d4c6d48d28c82608081002ed4c6d48d28c8263808100352d1a6469438130e04000bf3ab52cc8d28680e6498000355094eb4a980a81040400f8f6894eb4a980b23020407d7534a6d48d28c80ee21810035ad174c2d28702c1c08101f5d4eaa35234a32038e620407d695aca5b5234a320719c21c0519a7222624630c420104070aa129b293303402080801ad2ac89b89384164604080f72ccc2dc499a03b1020007d55262a5ba933007621c000
private def guide3_2 : Nat := 0x1501ce000070e739c0000e1ce7381190c801900052ae572b843c1e0f02e7380540000404010101c2e73815064200a83214015ce0150108432020085c6738160
private def word3_3 : Nat := 0xb9346169ca0981000007b9368c2d3940b020008017168c2d394130200000f716d185a7281604001002e2dc30b4e504c08002007ca970c2d394232600000f7325485a6681604080002e45485a6682604000003e749521699a098b000000bd132c2d338130204000fa94d1a5a7600e0408000354596a96a982181020807b8a6e185a7280e0808101ee58a70c2d39407260400017545370c2d394431c04080f7225485a6680e04080002eb912a42d334430e04000d7ac51961699c0393020000d7b4a132c2d33843321c000
private def guide3_3 : Nat := 0xa801e0f01e0f00001e03c1e0f00000780f07802c1602c160b0160b0580b0582c020000783c1e0404043c1e042c160b08582c1610b0582c008
private def word3_4 : Nat := 0x2e71929a328260000003ee4d991151d01c08000047ce5a64454ac430400081f7266285a6680e04000022eb8b2e345174430e00001
private def guide3_4 : Nat := 0x442100580b0210160b0580b05810160b0580b0580b0582c0182c16004210000210160b0580b0582c080b0582c0582c1602c160b0580b0182c160048
private def word3_5 : Nat := 0x0
private def guide3_5 : Nat := 0x24c4e738339c01042e714e738739c39ce05ce097385ce008565960
private def word3_6 : Nat := 0xfab52a51b5080e0408001f56a46946d420701020407d4a6696d580381000007d4a4cd2dab0070204000f713122da340b0200000fab91a51b508160408001f535945b560160400001f535945b56016040000185c547546d42188b000007d512d22da30070204000faa26c45b4700e0408001f5f519498da9807a204000176a517116d1a0c87020000bb14a98c98da9419c21c000faa91d51b5080e0400101f546946b68c01c0800203eaac52b6a101c08000030b8a9558da84310e000001ae2ac52b6a10643800003dc5464c6d4a0381020007d51aca2dab0070204000f71509cda94070200000fab4652636a601d88000005da9d0a2da94190e00000
private def guide3_6 : Nat := 0x1390e1ce701a1c39ce0890560b41581ce700683405a0d0681ce70080660003300680d0e1ce70242210108840806840340b9c02a528000140000a1ce7381e0
private def word3_7 : Nat := 0xf7170a30a74070004000
private def guide3_7 : Nat := 0x1040680b0582c0161ce1ce70e7380040582c04e738739c010a1b01a140582c1614a1ce728739ce079e0
private def word3_8 : Nat := 0x0
private def guide3_8 : Nat := 0x20821658208596085865960
private def word3_9 : Nat := 0x0
private def guide3_9 : Nat := 0x1c7161c39ce050a1ce7014308339c0708
private def word3_10 : Nat := 0x0
private def guide3_10 : Nat := 0x248

private theorem shape3 : profileOK (outerLines 3) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame3 : frameOK (outerLines 3) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry3 : rules3.all (fun rs => rs.all (ruleOK (outerLines 3))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq3 : walk rules3 6 (root (outerLines 3)) = jobs3 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_0 : verifyJob rules3 jobs3[0]! guide3_0 word3_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_1 : verifyJob rules3 jobs3[1]! guide3_1 word3_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_2 : verifyJob rules3 jobs3[2]! guide3_2 word3_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_3 : verifyJob rules3 jobs3[3]! guide3_3 word3_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_4 : verifyJob rules3 jobs3[4]! guide3_4 word3_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_5 : verifyJob rules3 jobs3[5]! guide3_5 word3_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_6 : verifyJob rules3 jobs3[6]! guide3_6 word3_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_7 : verifyJob rules3 jobs3[7]! guide3_7 word3_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_8 : verifyJob rules3 jobs3[8]! guide3_8 word3_8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_9 : verifyJob rules3 jobs3[9]! guide3_9 word3_9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok3_10 : verifyJob rules3 jobs3[10]! guide3_10 word3_10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified3 : ∀ s ∈ jobs3, ∃ g w, verifyJob rules3 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 11 at hj
  interval_cases j
  · exact ⟨guide3_0, word3_0, ok3_0⟩
  · exact ⟨guide3_1, word3_1, ok3_1⟩
  · exact ⟨guide3_2, word3_2, ok3_2⟩
  · exact ⟨guide3_3, word3_3, ok3_3⟩
  · exact ⟨guide3_4, word3_4, ok3_4⟩
  · exact ⟨guide3_5, word3_5, ok3_5⟩
  · exact ⟨guide3_6, word3_6, ok3_6⟩
  · exact ⟨guide3_7, word3_7, ok3_7⟩
  · exact ⟨guide3_8, word3_8, ok3_8⟩
  · exact ⟨guide3_9, word3_9, ok3_9⟩
  · exact ⟨guide3_10, word3_10, ok3_10⟩

private theorem prove3 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 3) f) → ∃ colors, checkColors (blocks (outerLines 3) f) colors = true :=
  verified_profile shape3 frame3 symmetry3 jobEq3 verified3 f

private def r4_1 : Rule := ⟨0xb9a876543210, [0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12]⟩
private def r4_2 : Rule := ⟨0xba8976543210, [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13]⟩
private def r4_3 : Rule := ⟨0xb8a976543210, [0, 1, 2, 4, 5, 3, 6, 8, 9, 7, 10, 12, 13, 11]⟩
private def r4_4 : Rule := ⟨0xb98a76543210, [0, 1, 2, 5, 3, 4, 6, 9, 7, 8, 10, 13, 11, 12]⟩
private def r4_5 : Rule := ⟨0xb89a76543210, [0, 1, 2, 5, 4, 3, 6, 9, 8, 7, 10, 13, 12, 11]⟩
private def r4_6 : Rule := ⟨0xba9867543210, [0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13]⟩
private def r4_7 : Rule := ⟨0xb9a867543210, [0, 1, 2, 7, 9, 8, 10, 3, 5, 4, 6, 11, 13, 12]⟩
private def r4_8 : Rule := ⟨0xba8967543210, [0, 1, 2, 8, 7, 9, 10, 4, 3, 5, 6, 12, 11, 13]⟩
private def r4_9 : Rule := ⟨0xb8a967543210, [0, 1, 2, 8, 9, 7, 10, 4, 5, 3, 6, 12, 13, 11]⟩
private def r4_10 : Rule := ⟨0xb98a67543210, [0, 1, 2, 9, 7, 8, 10, 5, 3, 4, 6, 13, 11, 12]⟩
private def r4_11 : Rule := ⟨0xb89a67543210, [0, 1, 2, 9, 8, 7, 10, 5, 4, 3, 6, 13, 12, 11]⟩
private def rules4 : SplitRules := [
  [],
  [],
  [],
  [],
  [],
  [r4_2],
  [r4_1, r4_2, r4_3, r4_4, r4_5],
  [r4_1, r4_2, r4_3, r4_4, r4_5],
  [r4_1],
  [r4_2],
  [r4_1, r4_2, r4_3, r4_4, r4_5],
  [r4_1, r4_2, r4_3, r4_4, r4_5, r4_6, r4_7, r4_8, r4_9, r4_10, r4_11],
  [r4_1, r4_6, r4_7],
  [r4_2, r4_6, r4_8],
  [r4_1, r4_2, r4_3, r4_4, r4_5, r4_6, r4_7, r4_8, r4_9, r4_10, r4_11]
]

private def jobs4 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1088, 576, 320, 2080, 1824, 224], 7, 2, 2016⟩,
  ⟨[0, 0, 0, 0, 0, 1], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1089, 576, 320, 2080, 1824, 224], 9, 3, 2016⟩,
  ⟨[0, 0, 0, 0, 1, 2], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1090, 577, 320, 2080, 1824, 224], 11, 4, 2016⟩,
  ⟨[0, 0, 0, 1, 2, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 578, 321, 2080, 1824, 224], 13, 5, 2016⟩,
  ⟨[0, 0, 1, 0, 0, 0], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1088, 576, 320, 2081, 1824, 224], 9, 3, 4064⟩,
  ⟨[0, 0, 1, 0, 0, 1], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1089, 576, 320, 2081, 1824, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 1, 0, 0, 2], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1090, 576, 320, 2081, 1824, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 1, 0, 1, 2], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1090, 577, 320, 2081, 1824, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 0, 2, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 578, 320, 2081, 1824, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 1, 2, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 578, 321, 2081, 1824, 224], 15, 6, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 4], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1096, 580, 322, 2081, 1824, 224], 15, 6, 4064⟩,
  ⟨[1, 0, 0, 0, 0, 0], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1088, 576, 320, 2080, 1824, 225], 10, 2, 2016⟩,
  ⟨[1, 0, 0, 0, 0, 2], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1090, 576, 320, 2080, 1824, 225], 12, 3, 2016⟩,
  ⟨[1, 0, 0, 0, 2, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 578, 320, 2080, 1824, 225], 14, 4, 2016⟩,
  ⟨[1, 0, 0, 2, 3, 4], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1096, 580, 322, 2080, 1824, 225], 16, 5, 2016⟩,
  ⟨[1, 0, 2, 0, 0, 0], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1088, 576, 320, 2082, 1824, 225], 12, 3, 4064⟩,
  ⟨[1, 0, 2, 0, 0, 2], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1090, 576, 320, 2082, 1824, 225], 14, 4, 4064⟩,
  ⟨[1, 0, 2, 0, 0, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 576, 320, 2082, 1824, 225], 14, 4, 4064⟩,
  ⟨[1, 0, 2, 0, 2, 3], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1092, 578, 320, 2082, 1824, 225], 16, 5, 4064⟩,
  ⟨[1, 0, 2, 0, 3, 4], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1096, 580, 320, 2082, 1824, 225], 16, 5, 4064⟩,
  ⟨[1, 0, 2, 2, 3, 4], [2112, 384, 640, 1152, 2176, 2304, 2560, 3072], [1096, 580, 322, 2082, 1824, 225], 18, 6, 4064⟩
]

private def word4_0 : Nat := 0xd5c66e8d310222c00000070f74343451ad882c00002070a99743514ae022c08000068cac8e868aa5910981020047c31b4d81a2a96c4640808111465352a34cc62a302000001729052a355c64320204000a3277151a8cc14581000000b9574151aae420d01020006174b282a355c64380404080e3270845a2ed10581000006bd960d85a2e4409810200051a9821b0b45c68310404080c3ab5c08b4e922230204000c2a36045aacb1058100000614e4ec08b559220b4600000c2a26c08b55962130204000e31cabb022d564884d18100030ea99422d565882c08002030bf272845aac91058b000000bb1a6888b55970190404080bf2ceba222d564c02c98100005d8aadd1116ab26035840810170534a538a16c5540400003a8d2d10a7939590e010100068ca598a713c58a2c08000068ca58294e2b1b20d0802000f1b59650538ac6c87008401038751c211a8d943160400003f0c6ba423119606681010007e18d75908d46c819a04040a0fae52982349cac1520808003afad9963084611160400003c5394a604f272b045a300000ebf1a6b08c56181990404001d41ca5958462b090cd2302000e156ecd09c563808b0200088c29ca43427158d822c58000070a8cc6c09d563608b0220090c3d5ab72845aac91059a02000fc3152d958462b090cd6102200e16914c2ea85b41501020007c31a2985a54b70380404080c2b20b85d4e1a82a0204000c2bb4385d4e1281a02040001aa2d50e1693a4c02d88100006acca442ea70b41508020407b8d7442ea85940588020000dcd75d10baa1650522c080003535ba217542ca06840102030a8e4d8b0b4a9660526808101afc6d301693a588a410102035e6b8696102c282c08100030ab156105a4cd620b4604000a35ad834b8a1710320808101c65caa2985a54b701a4604080bb9acca585410a0b0204000bf6a602e175386a08c58100030ab352b05a4cd220b26040001adcec54385a4e930310e2c000d7d2dc14b8a165016044010037ced94885d4e168195404080c2dcd58c1693a4882c58100030b738539416952c882c3a900030a8e4e560b499a44166808101bdeb189b1616952cc10dc0b0203e0b3ae161215831c0104000f18ab6b05a8a5708700808111f5563b0c09580162c08800068cd1504a5a8a56c852680800385b0b62995a2e440c8220040ef69d0e82976231b409a902404614d9ab30d081813700410109eeb2b3298140426701010007eb99b2970d0842131cc408003bd29b66c3428084c581082087d73364a4435a70b4073102200fd4dca1943514ad82647010007eabe5ab8e829a74910e2316000ea2974d2c562211c4439902404617557172114b89c2d0c27098803f029d70b090ac18e010102037be135c62a8c04458802400519a2a094b514ad90a4d0102037aced20a5d88c6d0266440101afa71d6414bb118da04dc0b0203dd6c31d6228c044e02020407d4e7652e3a1070223988102007c55b0bb1d0a06117038081002ed51d6462b3118ca08ce0b0202f075a532c562211c44593380406bd6bf5a5c62b3118ca10c3b832037b91acd958423088b02104101f156c66c76050308b82c20081f77c95d1d80b5147590398b102205c622cc5919581604000017752a8cc413245160400005773352cc411685160410001f5bf44198aa30b02c8020202ef6ba88662b118c0b4040101c296e105aa8b420b0200001c2dc6220b5516c4262c00001eed5c34b41168416080800146d5b5016aa2c882c1000206efa9b11a5a08b620b1600001a3655460b55a244160808101c678db082d346a1058b020006a2ead460b55a244a4201010387a72ad405aa8b22433404080f765622d5099620b0404000f71c6545aa132c416401010146bec8116a551b20d2004040fbb435c2d508b420b0480080fabea32d0a1a060b0208000bf156d8cb54265084d50100006b7e4196a58d420590040405df53608cb52c69108cd010202ee545196a8acd10981040046f553ac65aa13284162c08001f5b4c5016a58d32059010080fb8b58ca8b54265882cc8202038da951a80b52c699188d010223dd954cd2a08540c58202000f19629c20aaa99430e2c08001eeab54cd2a08540c59002080d1abd6384152c29061cd0102035f5ef6384152c290784d020207dcd645d6a08d404581020800ddab642e950285061d50102006e6aa8bad411a80871604000faeecd48bad411a80a30e2c000a32d7931888d4620c98b040406a37b3228b111a6281b2862c080bbda6232c4c389822c08210068cf1b5320a9615030e2c40003c53f7c9ca0aca98430e2c58001c666db1474a8214438c680880370dd5c6b28152a86066a18b0203eaa5f5a2a0815058b0280802ded8ca710b73021164010101ee74cb5328482a05a63404080dee85955a126a0322c80110086f99b6540a723a9908cd080207dc533a3a5561a28416640820178794a6868a12c42168c59a02035e7346989ab044e8264981100b0b72d4c6d02a3b1a84612668401d45d594ea7038a027010202068d4ab2c46a703898239881020aeeb532175420a883263808101ee7eea642ea8415106691870202eef5b6172a84429064c7011006e18dba570b09cae2409ac21c401a32f7530b9542214831c4c5810185dd695e25a08cb11818786e0580d79ca9d594ea7038a032499c0407eb6becc423b1808872020082ded2a585d5038e8088b64042081b9d4d559b140dd8022c498e1007ebab5f16aa8c35202e0381080a8ccd394a54b1a0a3608e6234082
private def guide4_0 : Nat := 0x55520a0e0802080206000108485480002000020008000008200200001085480002000020008000008200200001085400000000004000040401010100010a91004000002044201080808002a04202002a010a80a000a8410810800b002aa90507040104010300044411c700501c10104100104004030000842aa810004000004100100008410010001202020081042010800021554088402101010015008854021501405000555020854085001554082155021500000
private def word4_1 : Nat := 0x5c227292b4ac0b0000000de9a1d46235302c00000006ac4ae54538881604000003576072a29c44190200000c2b82572a29c441902040001ab15e6a14ea2058000000e14d61a913a8116000000035623cea29c440b0200000c2b3288d356204580000008bac1566a151b2058100000f1a9743522ad022c00100030ae3a1945568416040000187a6b821454a83160408001f0acca234d588134040000387b5c62b50a8d114440100068ee54f1854785460000101bd26871188d4c0b000008017596070a2ac4c2902000801a993066a2a54c190200080175d2c0e145589852048010187cdc42b255744460000103ee653a1c8b014870000080c397131592b5a2230200080d41a651516884e0b0000081c3ad62a2b2556c44620001038784ba1a311685160008101852e3a1a25568416040010187a5d70428a95068c0811002fd6c22585350a6098100200e1ed8da163454708a280088037e8132a152d60980000006f4d0a14ca75c04c00100007c1a86b2b5b00b0000000deaa143594eb809810000051a5cca854685160000001bd2e885329d500b00040001f59432a152a60c81000000d597442994ea80c810200071a340a854b431600000018536205329d620b0004000a348d02a152d0c98000000d18db102994eb1098002000e15bb014ca75082c00000070add80a653a841604000018775d80a653a84260400003859582a152a0c58000000614bb014ca75082c00100038d6560a854a832604000018565d80a653a84260408001c671d0532b4428b0000001c296ec05329d420b0004001e338e82995a214581000006151b102994eb10581020007c2c9582a152a0cd0100000ebd1b6205329d62510220001e31ce2a595ad11181000007c0dd62a594eb1190100000d18ccd530a96864c0800003ea56ad530a9606c408100038c63ca9854b4316040000185683aac6559085204080002e34d0ac2d191832040000387aa4a158ca7190c40880006fce04ea854748260400001877454ea854708620408001bd22a74c2a58c230200000bf2213b0c46d6098100000617322a74c2a58c3116000001f1883a6152d60c81000000dca883a6152d61481020000b99343a8c45a80c81020007d727287542a3440b3200000c2bba415d50a8d10651810003dd6354285400b0e04000017e7435626559084604080017e3485622d19182604000037eb608ac4ca71908c80100077a986b58cab2108c0800007ea8b541d150230e0400001bd4587654cab1108c6800002fca90b585a32304c08000046a6a902d6329c64310e00001e31898a6152d0c3810000061ca898a6152d0d181020005c2921d08c4428c981020005c1eb03a142a0458d2600000d41d640e850a8116c438100035e5942b85a32502c08000045d53686b194e42118110000e1d92e868c45a145810200071b231d18b2b4428b1a00000a316a86ac4cab210a438100006a8c30588b46260988020008d5d30c1622d1898321c00003bdd546e0b1329c44437004001c2eb102994eb105800004051eeb1029b5491058002040718c2814daa6884c00002030f758814daa4884c00102030aeb80a656a841600001018566c20a6d1a841604001018566980a6d5284260400101c671a0532b5a20b0000080c2975c0532b5420b0004080c3ab6205329d620b0200080a32b2c40a6d5244160408801f5661a0a6d5284320400101f046d3014daa5094840102030af43626d5881160400001c63a946368c82930200000e2b33589b5620458100000519cd0d89b56204581020007b9dd118da388a6408000035ecea518da320a6408100028ccc4226d59411604000018572c2226d5881160408001c630a0536a9a2130200000c3bb620536a922130204000c2ba6029b54a1058100000615d8444dab1022c0800003eab3b0889b5620588b000006f4b0694e235404c08000030ad1a6029b54a1099900000615c3414daa5082c08000028ccd3014daa5082c08100030ae19444dab1022c0810003ea7332889b56204c8b00000614a72c2226d58811664080014655854a713260320408001f558c3414daa508645800003ebbb34c0536a942198604000a339a1b136ac40a302000801739443136a544310200080a33866b136ac408b0200080a329743626d5881462008101f0760a426d508c32040010037b7508c4dab210c440102028ce18844dab2821c08002028ce5b0889b562043a0020407199948c5b532149810004061dcb611136ac40a32004080c2b90d1536ac40a30200080c2b9611136ac40870200080c2aae58444dab1028c68002030ae1b044da95024c0800203eb739611136ac40b10e00080c3a65a1138b5a08b0200080c3dba94226d5901462008101465299444dab1021c40102030a8b2651536a9420b1a00080d7aba5b0889b5620548e0204061d4a651136ac40931004080fadce19444dab102643800203ebbaba94226d5901710c08101c63a154b6b5a20b0200000a313aa85b50c1498100000519eb142da848a2c08000030ad69552daa4882c08100035ed6b142da848a6408100028c4d4216d43051604000014664c4296d53441604080018764d4216d43052604080014626a10b6a1828b0200000a32310a5b54d1058100000519a26214b6a9a20b6200000e3235085b50c1498100000719526a10b6a182933200000a3355410b6a1228b0204000e322a885b50c14581000005fae55410b6a122991600000c2b26514b6a9420b0204000c2e4c99452daa5082cc8100035ec9b042da850a640810003ddbb55410b6a122998604000e32ba554b6a922230204000f82ba554b6a922320204000f72bac54b6b122290204000a3226654b6a9a20b0204000e31cae9552daa4882d4810003dc89d152daa6886408100038c53ba554b6a9220b6204000c3b25414b6a9a2230204000e3226214b6a9a2070204000e35c898852daa6888c68100030ac99452daa5084c08100038cf225414b6a9a2134a04000a3225414b6a9a20b0204000e31cac5452daa4882d28100038d91a6514b6a9420b1a04000fae4d626514b6a94229321c000e32c699452daa5082ca810003eab3c545452daa488643e10003dd654ca050a1c1a0000101879684ca915258320008101f0a1d8562a8518b0000080a3534165488d4c190200080a339732a151a14580000407c0d0ec2b15428c580100405c1482b2a150274c880004061d5b426548a92c190220080e348d02a95650c5800004061cc8d02a95650c580020407c2c9582a152a0cd0000040e1e3b5a0548a921930004401c3c71d0542a3428b0000081c2b36105368d420b0200080bf5d2830aad18982604008034672b05629c428b0000080c2975c0552ab420b0004080d7b92b05629c42990200080c3d36960a91528326040880187ee3a0a8546851600008038731c74150a8d0a2c00802070efc74150a8d0a2c08010030ecc8e82a151a145811004061ebf330552ac418b0200808f85ba52c1522a5074808810078c738a1c54b43160400001f02f3899a557443404000037e33354c2a5a1990200000de95ab50e2a581990204000e318f2a6152d0c58100000714acea8715640c588020000d4d30588b46260c81000040d5a9584e52ab84190204008c2ba138a951c20c810000061e9a1388956460c81020000f8851c28a96b02c08000038c884e991535832040000035c98b1c54a8d102cc8000028c6ace14547051604000017e2aa0e1455918162008001c6b08ae95152983204400018555d11c54a8d106458000006b9382c7152a3440b3204000deb8d568141830581000000b9d0d56a151c20581020007c2b35089b52c04d01000008b9d902ad42a3640b200400117561ccd52a3440b0200001f722d5704418a4581000000f5561ccd52a3440d1600000f8566c1136a5409a0200001f7655873354a8d101cc8000068c62629455943160400001462aa621455903160408001f570d61a913a813204080018558cac328a75081cc8000028c6bb03ae229c44190e04000c2966c1136a5408b1000001d7dae315a8546881604400038564ba1a9156811604400018535c74328aad082c6800002fcab918ad42a3440d1604000faa8cca226d58813220080038766b32889b5620459900000ebf2b5c62b50a8d110cc880006ee64cd530a9686640800203e055d5aa6152c0d90802040718c8f2c695650c5880004051b1a4556168c8c191000081dc15adcd434ab206c840802068c7588bc546c5160400001f036e88ba556c4340400003857a345dab1220b0200000fa957445d2ab62190204000e31b6645d2ab620b1000001e2956645d2ab620b1004000f8156e88ba556c43404400023521585a2ab700b0200000c2954285d2ab701902040001a90ac2d155b8058100000718b0a174aaec06408000030bf1a142e955b80c8b000006f4aa842d155b80588020005f8b42168aaec02c08000006a72a842d155b80c8b00000718d62c2d155a80c88020005fb1aaa10b4556e01664080018736c40ba556c4160400003852ac40ba556c4160408001872ad88174aad882c80100068c6d50168aad882c08000078c5c40ba5574416040000185e8d88174aad882c6800003e06b54188ab206680800007dd71b5405a2ab62190e00001a3155405a2ab620b0204000e316a035152d0c581000007d6e35405a2ab620d1600000d798ec05a2a342990204000fadc5550168aad886438100030e6daa02d155b1058110000e14e6a83115640c58800000df8e56a80b4556c41a2c000038735ca0b455684162008001af39d7282d155a1068b020007d4a6d50622ac81990204008e362adaa02d155b105d110000fd51ceab095640d4810200051ae82a99d2a364310220001c3b41395a2aca4290204000d7a26b54888111990204000e33dd04e568ab2906518100030b940acad151b2148802000ef512eaa444088c588020006bdab23aac05080b16a40800037529a1435a86306408800046b728dd0a3a54708328c40003874484e9915358320408001c67bd163b114ea20ca3020005f9428385454d60581100005dd3d650ec4538881664080003535ab250ec453888521cc8001f067188bad5344340400101857319634d4a811604001014636632c69a95024c40102038af599175aa4882c40002030f91c622eb54d10590100406159b082d346a105810004061d536105a68d420b2004080c3bb5405a68d220b0200080fa96e505a2ab42190200080bf5cad50169a34886438002028ce9a608d352a043810220071942a08d352d0458100040614d7298234d4a8116340010187749b0469a95024c0811002ee6eb298234d4a813238081018568d50169a34882c08110028c5b50168aae882c40002035ef536105a68d420d1600080c39b1ca0b45568416400880187c9d36105a68d420bb004080bf23a145d68ea2190204000c2b98cb1a6a5408b0204000bbb874b1a6a540990204000fa9ce632c69a95026458100030e8e31175aa6882c40100006a73a117622cc06440100030f9338c45d6a9a20b3204000a3334c05a6a9420b0204000a31ac1a5a88b50190204000fadcd550169aa4886438100038ca150469a96822c08100030a6b94c11a6a5408b1a04000fadce1b0469a95026438100030b7346530469a95021cc990002fc6b4296a22cc02c4010002fcf1b4c05a6a9420d1604000c3975454169aa4882cc810003eb7335550169aa489243990003e0ecd4cad352a0590102200519ca74b1a6a540931004080f77ce5c658d352a05c07020407d5187451daa360990220080f817acd4cad352a05319022007d4cb1a3a95660cc81000406f5ad5e4658a921991004080d795ae2d1b2a86066409010070ed04e3a8a72906408100006aabac276151c20c8110000fd562ea74441884c88020006bea76b11aa54688166408001c55a1d5479ab2022c40100405cb5aeb09d854708266440003876828e54547483204080002e50a0e95153583204400002e7950ab95151c20599020000b93b2c0e54538883264080018535ad04ae5453888321cc80017eacc29846214580000000d48a614da35402c00002006ac530a6d1aa0160400001f572a655099220b0000080bf4ad4298509145800200061f50d429e54980d00020405fac21952a85302c0800002eecb2214ea65402c0810003dca56a14c2848a6808100030ba964429d4ca82c02020407d5c6694c235082c0000006ef5e7294c2a4882c0000207dd5b3294c265082c08000070a6560a854a831600001018535c0532b5420b0004000e31b5c0532b5420b0004080f7585d2a050a0c581000007b996652984ca105810200061cb8e82995a21458000040ddeb8d52985491058002000fbb591aa530a9224a0004088d7d90ba540a1418b0200001d7dad994a61328492041000387663a0a6568851604001017756354a615244160408001afbab8a94c26489241010203eaad8552984cb12c0104000ebcb363a8845a1118100000fd49ad584232062c08000035f54ad584230868c08100035e5995d4422d082c0800007eb4b32ba8845a1148202000fd598e9a9854a10581000407d598e9a9854a105810200061d9a1d3538a950290404080d46ba04c235105c320808003a85ac30388d46263808040408f9429d872b2b02c0800002ee60b1c44a95308c0800203eaccaea211684160400001f554995d4422d088c58000006f6521c462d530680800202fc8c298472a0382c08100028ccd05388e56461482020406bd932ba8845a10581020007d5526575108b420b1600000fabb8995d4422d082d18100005d4b343a8c45a80c82020405c2b5604c235105c164c0800185a99860711a8c4c6134040801bbaccd510ab42070200001bf5acb95a211684460800103c654c4297532c40e0400003f5d4b2e568845a1118700000f18d298b0d4640c3810004071a9858a8e5620c3810200061ee913161a8c21a30208080175263b1108c41870204000faea4c762211883161c00001f5f7131d8884620d187020006f4c85cb1108d418b0200101bf2359562215903160410003afd6e6558885640f08210040dfa9a5ab1108c818b0404001f77c696ac44232062c3800007ebba34b562211903550c0800387a6172c4423506340810403ebb985cb1108d418b0e00080bf66a96ac4c2b2022c3810003ebba34b562211903550c08101afa6b2d56a051c0688210040fd775638ac44230866a1810006fc5c2a9613b44260400001772dc2a9613b442604001017e2e950b09c828b0200000bb996150b09c62930200080bf37628584c914581000007b9a72aa584c910581020007b9a7628584c914d01020005f9bb142c2648a2c0800002eee3b142c2648a2c08002035ed39552c264882c08100037b5372aa584c910582020407b9a7628584c914d01020007d5a8ec50b09922d80204100a3268885e4e414581000005194a8885e4e31458100040615a710a5d4c91058102000615ace214ba99220b0204100c3b4ea10b89922930204000f8359d421713245a40408201462d110bc9c828b0200000a3275a10bca1228b0200080bb96e154b09da2130200080bf2c5c2a9613b44262c000017e58b70aa584ed1098b0004061d435085c4cb149810004051be4ea10b899228b2600000e36e9ba842e2648a4e1800202eed3b142c2648a2c08100028caa8216d424516040000146b955042da848a4c58000030ac99452daa5082c0810003eaab4e554b099220b2604000f7226c50b099629a0204000bf64d3b142c2648a2e88100030ed35442e2648a2c0810003e0d66a885c4c9165010208061d42a885c4cb145810004051be4d510b89922931600000e36e9b5442e2648a2e1800202ef4d32aa584cb10c82020407d5569caa9613244162c08001f55aa6e554b099224a1604080faa30d8a16132c5b004082017ec9a7628584c9145d1020005f9170aa584ed10981020006bd16e154b09da2310208080bf22e154b09da2130204000f823652a9613ac4680410101ee44b8a9615344540408001ee44caa96132c4160408001eef9572aa584c91118b020006bd1362a584cb10981020007b8e55d8a9613244268c08001c6563aa96152441c0408001f055c7552c2a488b00810402ef4d32aa584cb10c82020407bae55caa9613244164c08001f5f956e554b099222a1604080d7d34d8a96132c4320808101ee59d762a584c910593020007d7155bb152c264886b08102030ad35052ea64881c08100030f736a0a5d4c9111810404071b1a6214ba9962070404080e35cab8852ea64881c58100030f56adc42975324446380810187a69b152c26588541010203ebab4ec54b09922130e04000faef53762a584c9119430204061512a0a5d4cb103810200071be55a829753244461c08001c658d328a5b54a1038b020007d7555672aa584c911187320007d7528d8a96132c4261c08001f5c57b9d8a961324427843800187a699552c26588341010203ebab4e554b099220b0e04000faef5372aa584c911543020406bd7ca99552c265882c7010203ebaaab39552c264882c3990003eb8a5ab72aa584c9105e11c0407d772a9b152c265886a1810203ebf2f73b152c264882e8870003eaf588ba11644160400001af75d88ba11644160400101c636988ba152c41c0400003f066d311742a5887010002075e6d8517422d882c08000075e558517422d882c0810002ee6db0a2e845b10c8104000fd5d8d1742a4882c08000038ced8d1742a4883808002007d942d1742a6881c4010003e0d5b1a2e854910e02020406f7bb1a2e85491058800000f1ac76345d0a9220e0200401def56345d0a9220b1004000c3fd6c68ba152441a20101018769c2d1742a688341080007ead476345d0a922190404401bf2a8c2d045b14581000000d5108c2d545b80581000407b94a8c2d045b14d010200051b52c185aa8b50190404080bf2a542f050b14581000000dd10542eb54d805810004051956142ed45980d01000405f9334a85e0a1628b26000001f1cad0a175aa4c02c98002006a504616aa2dc02c08100006a5a30b5517a01604000003db884616aa2dc02c58000028c6b0616aa2d406808100007cb1ac185aa8b500b2604000bf394b85a0a1428b02200001f3b5a10b5516603404401017e35a10b5516601620001017ecd54e1682848a2c5800002fc72ad085aa8b300b16000801f2b5a10b551660340440101af39aa9c2d046114c8b020000fb156b4216aa2cc04e48802035eac4696822d882c0800006fd4d88d2d045b1058200040ebd5b0a2e845b10581020005f9dae1a5a08b420b0204100d7ab6234b4116c4320410003afb6370d2d045a1288104200e1d38502eb54d1058100000dfad6d4a5a08b220b0200101c3aae205da8b220b0200080c2fcac40bad5244161c00001c6f95b102eb54910587000405df58f2065a8c21990400081e32c5c28175aa6882c9800007ebbaada94b411644350c001037e36c4696822d882c08200075e6b46988232062c0800007ddf1b11a5a08b620b0e00001d79ae1a5a08b420b0204000f77c6b8696822d082c38100035f5568d3104640cc8202000fd7735b8696822d086a1810006eeec2e9682a5082c0810002fd556a52d045910582020405dd56a53105490c581000400d6b513a5a0a922071600000f77cab5296822c882c38002035ea56a53105490cc81040407d4f6a274b415244164c08001f5ddaad4a5a08b221a8604080d7d56234b4116c4162008003af36b6a52d04591248804040ebcbad1a6208c818b0200401d7dc6c4696822d882c58000077baa2da94b411644862c00803afb4b8696822d082c40102037aa956145d08b620b1604000f76e6c70d2d045a105c3022007bad35a34c411903b00840103eed4cb11a5a08b620ba220001e3231954c0a5a18e0204000bb954b531a14343520408201f046ba553029606700820007e1b6b5950d0ac81b40420081f85b2b8a1a14243580808003ee44b8a1a14343160408001f5354ae28685090c5a3020006be9a6b54c0a181990404001fa9cac95aa605090cd2302000f19485aae052d04701020005dd570b4e509ca0a90208080f83d4d6ab814b013808081003e45c31a8e856504399020007d5e469ad434286066918102037abc8eaa605090c58110000ef51723aa9814243160500803af5e171434286862c08802035eb591d54c0a1218b1604000c3956cae28685090c6aa020406f5130d8a3a146c1160480803876ad8ec50d0a1218d3404001fae2ad92b54c0a1219ac204401bf151160aab00e0b0204000a335028e15542585208081018766109d322a6b06410102006a9e33260da810e0b2604000a3568d21386d50c60d23020400d512a305540870581020007b9e44a8e9413344168c08001ee58d363a504ca10593020007d75711363a504ca10587620005dd185070a8a9ac0b0204400dc56ac4182aa04b82c58100006a5ab028e1554258168c40100354cd84470aaa14c0b2620080d4676651060aa812e190e2c000d7fd6634a0e15543188ae05810146a6972c28285063408104030af291a14caa121871604000c3ea618ae702ad825410110070af551a9614142431c4c08003a8c55b1a961414243398410103477a94ec682b2023410102007c5aa53b1a0ac80871604000c2bc8d29d85050c0c7230204051973298ec282a5063898102006bbb4618ec682b1021c39900005db9d6529d85050c0c3c37004051ad30a9634146c11a080880235bcc65cb0a0a141871604400c2fc9591d54c0a1218d0e2c000d7fd51653ae209c80d11c04401b86f6e51a961414243390c58003af46c28ba116c416040800177a6d8517422d88641010202fc8c2d1742a6888c4010003eaabb117422c886808100007c53b6345d0a922073204000bbab698a3a146c1320410101ee5198a3a14741160408001f5354a628e851b0458b020007c15a6c51d0a3609c0208080fa9ca5a628e851b04d0b020406f57d4c45d0a9620b0220080d7a2e145d08ba20b10040001f2ced8d1742a4881c58100037a8b7622e845910590100407d7151d8d1742a4882e8880202fd5588d2d045b10582020406bcd70d2d045a10581020007bbe35c34b411684161c08001afb5b8696822d08641010203ebb9adc34b411684350c08101af55a94b411644160408001eef956a52d045910587020007d4f6a274b415244164c0800035d59a9a94b4116440f44580017eb1b32c6828d022c10102035e7e8d996341468116380810185b9ca608d352a04587020000d5566c6658d051a04399160007d4fca952c6828d82685810203eb973ab6658d051a045d11c0406bd16d4a5a08b220b0220080deea8b6a52d04591218b100406bd6a6c28ba116c4162c08001f5f9ca5c34b411684921c58001eed4db11a5a08b620ba220080d7b35a86b4117445204082018731b08d722ae906410102028d4aad8463b54708348c081003e5735086aa0c182c08104006fa9d5a86b4117440ea408201eecd195431a0a1629a0e04080fa958eadd86b41168416c4701017752340c6a2ae902c08110006acab028635546c8168c4010170a7291021aa83660b2604400defd614da06355470886e0581014656952c6828d823408202030a7e54a9634146c11c4c0810035c6ea9b46c6828e021dc43020351f52e980b4d52841c1c0810035fad2a152c6828d821c7190203eb8f3f6ad9963414681338470701bd3aa90d55c0a3608b1c04080d46f4d50a9634146c1390c58101afa6d2d1b028606641010006ef7485a7284e504c8202040719431a7604ed04701020005f8d52169ca13941262c08001f0a6da5a36050c0ce0202200ebd4a654e908b620b2020001c395acae23285490c69a02000ebd125a8d50a3a08b0220800faab8bacc3504620c593022007d51acba9d814701322080203eec8eb6968d8143031744808034666829952a8630641010203eaa955ca828e026808100007d9981466a2a5ac131604000defc4aae541470116200900035aca908654aa14c131620080bbbd558995426488645810003e1593a895908aa1386438b00037ace522acd411644266408801bdd5d46421952a85310cd1902035faeacaa540a181990808081d45d4a75c4139013808081018578d90ba540a1418e26040801722ec2eb88271021cc810003ebf3d642eb8827102643870002e16d653ae209c809c1008081c2e66d90ba540a1418ea2044011a9ad12d56a051c04399022005c37b71919a6208c419c862c0801aea6965aad40a38087b020801
private def guide4_1 : Nat := 0x2a040030000440040000300001000c0001100100000c000248400000000000000000000000000000000000000000000000000000000000000484000000000000000000000000000000000000000000000000000000004000000000000000000000400000004000040404000420000000000000000000000000000000000000000000000000000000000000140034000d340800000000000000000000000000000000000000200000000002d0008d0800d020000000000000000000000200000000800202008080020340034000d02c0430002cb09100400000204202002c2b2cb002a440004000030004440004400004000000300001100100000c0011000040000030004440001100000400000000c000242a000000000000000000000000000000000000002000000000000002000000808080200802000085400000000000000000000000000000000000000000000000000000000000000000040000000000000000004000101004010005a68068002900400469a10684000150000000000000004000040401010100404040015000404010100151a10054685005468500015222008800080000001022100840404004088864040210190100055965800
private def word4_2 : Nat := 0x1c5ceca518b20c580000007d758e945aa84320000001f53ac74a2d542190200000e327a528c56862c00000030a84d2b2d5641900000001758c55196a220c8100000616b81525aa84160000001c669c14a2d5a20b0000001fabce0a516aa10c8000000fd5d702a4b55086408000038c6ab0528b55882c0800007eb5c0a92d542290000000c2a134acb55906400000028d60b9465a888320400001c68d05496ad10580000000d5a63588b5210a400000070b109a565aac8320000003c651a0a92d5a20b0200000d7d718aa32d444490200001c2c0e675189a214800200061650f4a8b51106400100030ae095ca8b51106408100006b2c0e545a888320008001af72c0e545a888920408001c50ecb916a220c80000000d6b116a5a888320000000357588a92d550190000001175ac45596a220c81000006154a145596a320c8100000e150cec45a908320000001c5ceca518b20c580000007d4eb1d28b55086408000038c9e94a315a18b00000001ab943b116a220c81000007d6562945aa8432000000185683d622d484190000001c2d701a8b55082c00000038cd382945ab44160000003f575c06a2d542190200000e31aac14a2d5620b0200001f7270188d5a86a400000030ae0aec45a888320400001c58f0a516aa10580000000d5a63588b5210a40000007ea6562945aa84320400001af7250ec45a888920400003c6a2572a2d444190200000175b039516a220c8100000615895ca8b51106408000038c439594626a85204000018568572a2d484190200000fafcc4ae545a888c264000018568572a2d4841902000001aeaec0e545a88833240000185a1c4e96a220c8000000615d0e168b55406400000078a1d9722d444190000000c2ba1c2d16aa80c81000000d6b116a5a8883200000003575886a2d550190000001c2ba1c4e96a220c81000000dd55442d16ab80c8100000d1844ee85ab48320000001c50ecb916a220c80000007d4a76108d40466400002037aecccd45aa843204000002e7250ec45a88832040010185a145596a320c8000000616851165aae032000000035ac44596aa80c80000000d5d622acb51106408000006aeb11165aaa032040000185b104596ab10580000007d6c41165aac4520000001f532a08b2d562190000080c2ca145596a320c80000407d6b81165aa84320000001f575c08b2d542190200000fabae04596aa10c81000006f541a565a8c81600000018556208b2d5620b0200000faab104596ab11481000006162134acb5590640000203ea8ca822cb55886408002030aa50a2acb51912408002030aa851565a8c83200080003554288b2d5702900040001aa544a596ab80c80020000b9cac45596a220c81020000dddac44596aa814810200071a054c65a8e8320000001c68153196a3a0c80000006f6315465a888160000000358c55196a221480000000d5c62a8cb51106408000006ae315465a888320400000358ee519aa220580000006143b9466a88852000000185905ca32d444190000080c2b62e519aa220c80000400d7395465aa88160000001850e55196aa2148000000615e12a8cb55106408000030ac395465aa88320400001bd918aa32d4440b00000801ac8c55196a221480000406f5c62a8cd51102c08000030ac3954662a885204000002e72315465a888320400101af72315465a88892040010146b055632d464190200000e35162b196ab21481000000baca158cb5190a408000005d650ac65a8c85204000002eb250ac65a8c83204001002eb250ac65a8c852040010146b02aa32d4641902000001758155196a321481000000d7462a8cb5110a408000005d6315465a88852040000146ac4aa3315441902000001ad4e315465a88852640000035a9c62a8cb51106548000038ca340d65ab4416000800185905ca32d444190004000c2eae04596aa105800200071ad7022cb55082c0010002fc6d7022cb5508640810002fc6d7022cb55086408100038ca341165ab4416000800035918aa32d444290004000fa952a08b2d562190204000d7b918aa32d444490204000f71ba28596b314c81000007d4e72a2cb55086408000006ae315465a88832040000035718aa32d444190200000fa99504596ab10c810000051ac0aa8cb51906408000030a6b81165aa84160400001f535c08b2d542290200000fa9ae04596aa10c8100000616a35c08b2d542073200000fad46b81165aa84c26400001c631a08b2d5a20b02000001758c55196a2214810000071aa134acb55906408000037af19504596ab12499000000d72718aa32d444199200000fa957458b2d5621902040001755285632d4641902040001755285632d464290204000bf1ba28596b314c810000071ad114acb5590640800003ea6c59165aac4320400001f53a2a8b2d562190200000173918aa32d44419020008017596052b2d464190200080175ac45596a220c81000000bad622acb51106408000006aeb11565a88832040000035c9d622acb511064c8000030aeaa145596a320c990000061458d4a62688520000001857446a531344190200000deca1a94d4d102c00000030ae88d4a6268832040000146ae88d4a6268832040000385163529a9a21480000006158b1d88b55106408000006ae50d4a5a88852040000146ae88d4a62688320400101c537468e2d5420b0200000fa979ca8b2d542190200001a3582b5316a220c8100000519409a94b52906408000006b9ca1a94b51106408000230ae84d4a5a908320400001c537468e2d5420b0200000fad47395165aa845264000018568572a2d4841902000001ae4e50d4a5a888526400001c6a84aa565a8c83204080002eaac0a565a8c83204080017ed4b46089a14580000000f682d19a2a981600000003d22168cd154c0b0004000fac35d88351022c0000003eb21aec41a8811600080017e27568c0d142a30200000bf132b46068a14981000005f9932b46068a14981020006f610d434a898160000001bd9086a1a544c0b0004000bf395346068914581000006f4981a32c45302c08000035f4981a32c45312408100030b0b06aad1420b0000000faca5c35088a0c58000000fd5c2ea64155082c00000070a5e21590aa83160008001afae175320aa84a200080038574c099655420b0000001f756654c829a10580020007bab6654c829a10580020008f9b361684450a1c0800002fce3361684450a8c08000070a5d30265955082c0800007dc6b32a6414d082c0810003ea736654c829a1058180000fd6175320aa841600000017eb0ba9905542230004000fab85d2d0a8a10581000007d498ea30445062c08000035f498ea30445070c0810002fd6155320a6c4160000003bd4caa9c113808b0004000d7a6caa9c11380c90004001e3366c2d088a14681000006bdca5c2d088a1648100000ebcd8554c829b1248100000ebca6555082a40e481020007d5232b8854d822c0800003eacb99d422681160400001f551199d4226c11604080017e71d4e105322990200000d7b55c4e105322c90204000a33ad070c299145810000061daad070c2991618102000615d303a9c55022c08000030aa2303aac4d822c0810002fd5195c42a6c1160400001f539232b8854d838458000030ae1703aac4d022c0810003ea732e075589a0688b00000617170b81d562681866408001466ae0e1853228b0200000f8349d0e185322ca0204000bf7ca3a9c20a6452724000017ea5c2d068a14580000000d582e16ab45402c00000077ae1ad520a684260000003bd8cd8a905441930004000d7d94b8a9054419300040011f22e3a7156c02c0000003eb2971520a8831600080003e2232f2b11540b0200000bf1b194e068a14981000005f9da194e46aa20981020006f5c35aa414d082c0000007dd61ad520a6841600080017eae90d530a6a01600080037e74b85a0d1428b02000001f3a0b85aad1500b0200001fa970d6a905342190200001fa98cd8a905441990204000fad4e84d530a660a220080023520a66cb118c0b0000080bf5299d03460a2c00000006a414cd9623181600080017e34a6740d1829300000801f2a2266cb112c130004080fad31aa414d082c0000003dd698d520a6841600080003ea29662d154c0b0200000bf5a0b3168aa60981000005f9140b3168ac60981020006f5c35aa414d082c0000202fd5d21aa614d402c00102007d483198ac45302c0800202fd690cc5a22981604000003ea418cc56229816040800146a688cc462a9832040010187a6a2198ac46314440102006a5c35180aa830e0008000354ec79320aa440e00080023590baa10544187000400017590baa1054418700040011ac85d5082a20c380000400bac85d5082a20c380020400d5145d31088c0c38100040615d2c272355021c08000007cec2ea70355021c0810002fd642ea84151062c0000206fcab2aa84152062c0010202fdac85d5082a20c58080040df9985d2d068a10581000406bec70ba5a0d142430200401bf591aaa1054218b0200001c3e2e22ac055a18d0204000deb52355420a843862008003af6ab2aa8415207444010203ea5199d40a6c4160400001f528caf105362130200000bf2a9caca05322130204000f72a8cae2113608b0200080fab2e571089a04581000007d5446571089b04581020005f9d2e571089a04981000407b99a5cae2113408b0240080bf1aa1aca053620b0200080de98cd65029a10581000005f954e565029910581020006bcb8cd65029a10c81000406bcd919aca053425102044001e905c7562aa80581000006f520e3a7154c04c08000006ac86632a94d404c08100005d6b85c5a26881604000003eb0385c5626881604080017e2ac2e2111628b0200000bf565585c4222c5622c000017eb1085c5626c826040800185a5d10b89c55106498000006bab81c2e2b1344133204000dea44474d29b80581000005f9dc4474d29a80581020006f4a223aa94dc02c08000006b7144475529b80c8b000000b9d4c465529980c81020007d4d4988e9a53300b3200000176eaa6232a94cc0661810002fd5988b054428b00000001aa811b1d6a320580020000fad0622d955402c00100006b1a2a3ad4c40b00000001a86a22eb44c02c00000007d6045475a8c81604000003561a88bad1300b0200000bf56a22c1508a2c0000002fd6305475a8881600080003541a88bad1300b0004000bf3ad44582a114581000005f9d8c151d6a220581020006bcd2c445d68a82481020007d6335160aa84160000001eeb29ca30d4408b0004000bf58cd4582aa11180020007d5c66a2c155082c0000203dd6466a8c351022c00102035f5c66a2c15509440010203eb2335461a881160000101eeb1aa8b0d1220b0000080f758555186a304581000007d498aa2c345882c0800003eae466a8c351022c08002035eec6aa2c344890c0800203eb19a8b0d5420b0000000f758cd5186a204580020007ba972a2c345082c0010003ea6335161aa84160400001ee76335461a881160408001af34b95161a2848604080017eb1aa8b0d1220b0000080bf290aaa30d4608b0004080d7ab1aa8b0d122490004080deb8d54582a910581000005faa8555186a304581020006bca31545868b12481020006bdd8d545868912481000406bed919aa30d440c31004080f7594ab186a304581000006f5bb152c154888c0800003dd64a558c351822c08002030f5bb152c154889408002037ae3aa960ac44260400001f52a52a961aac4160408001bd69d8a960aa44460408001c631954b055a20d0200000d7d50d5630d4608b0204000fa952954b05562290204000c39b2954b055620d0200080f755252ac61a8c1160440101f0caca552c155899040102007c903296cab601604000003eaa045475a8c81604080017e68351175a2604604080003551a2a3ad4c40b0200000dea0d445d68981181000000d510a22eb45c02c08000006b4a81151d6a32188b00000614e41a88bad130194600000dea4c4a5e2a980581000005df58c151d6a2205810200051aa0d445d68981481020005f9d2c445d68a80581020006f594a894b655300b3200000bf54ec60a8eb51102cc8100005db9a5888bad1502986040001abb1645868910381000000baa8555186a304381020005f8a31545868b11181020000b9d8d54586891038100040615d919aa30d4408e0204080d7956355161a2448680081002eb2335461a8810e04001017e56355161a24446040010035462a8b0d162070200000faeaa155461a8c1521c0000185b898aa2c345883518000006a898aa2c345881c08002006a53919aa30d440873200080f76aac6aa2c344898438002030a9382975a2440e04000002fd6335461a8810e04080017e34b95161a2844604080002e74b95161a2840e0408001f5f927052eb44886438000005c53b19aa30d440873204000f76a6972a2c34509843810002fcac6aa2c344882c08002006a8c8555186a304381100406beab1aa8b0d122611004080bf2a62a8b0d1620b0204000e2dc94c2975a244163400001bd3f28555186a30458d020007d7528c55161a2c4530c08001af54972a2c345090c4010203ddaab1aa8b0d122490e00080d7ad6c8cd5186a20648e020407d5c66a8c351022c0800002fc6c2a161a8c51604000017e3294630d4628b0200000bf136285868b14581000007d5c8cd5186a204581020005f9aae285868914581020006f542aa8c351822c0800002fc4d8a161a2c51604000017e72335461a881160408001af6ab8a161a245920408001eeb0aaa30d4608b0200000fa931545868b10581000007d5c8cd5186a204581020006bdd8d545868912181020007bac66a8c351022c0800003ea4b95161a284160400001f565ca8b0d1420b0200000faaae335461a881a22c00001f5d4972a2c34508661800003dd6466a8c351022c0810003dd4972a2c345082c08100030acd81179a2841604000018559ca428dd51021c58000030ae9d604596aa105e1000007d592e545868a10581020007d7172335461a881174408001bda992e545868a12199020005f948555186a304581020006bd58d545868912481020006f518aa2c345882c0800003ea6a8555186a30648b000007d75262a8b0d1620b9200000d7b25ca8b0d142490204000faaae466a8c35103245810003eaa4a558c351822c08100037a8ca552c355888c0810003dca46558c352822c0810003dc897152c346888c0810003ea89b152c345882c0810003eb8a9295630d4608b6204000deba89b152c345888cc8100037aa43558c351822c0810003eaac7552c34488a80810002fc89b152c345882c08100037a6a9295630d4608b3204000faea89b152c34588a618100006a898aa2c345881c08100006a89b152c345881c08100006a565295630d46087520400017546972a2c345081cc810003eb8bd6466a8c35102670870002fc898aa2c345882c08100037a7e50aaa30d4608b1a04000faea898aa2c34588a61810003dda9a5ca8b0d142490e040001a9af2919aa30d440873324000fab98d5186a204581000000d58b0a8dc55102c0800002fce466a8c351024c0800202fd5d10a8dc55104c0800202fc6528c61a8c51604000017e7ac2a30d1428b0200000e3151946b0d5a2150204000deb35c2ab05542130204000bf290aaa30d4608b0200080b82a22283ad0660b0200080bf290aaa30d4608b02040001f2a1a2a3d15840b0204000bf3b2335461a8812604401018756460a8eb5111444010202fc6545461a2c516040000170a22283ad0660b0200000dc6b2a2830d566130204000bf59022a3ad464130204000fa98e955868a10581000000f9068cae356902c08000037ae88546e2a88260400001f5d4c74aac345086498000030b4ba2151b8aa20c93000006be98e955868a10581020005fa9ac155c68a80581020000f8b80acec45506408000038d7195151868b1468b000005c29422283ad066191600000a32ac22a3d1584190204000faaacc74aac345086458100006b8b9182a3ad444198604000175919aa30d4408702000801ab98caa30d5408702000801abf8d5186a204381000007d7d729ca30d440990e000001a94e635461a8810e64000002eb2335461a8810e04080002eb2335461a8810e0408001857610abcd440870200000f77c6528c61a8c5321c000018529e842aeb51021cc8000005d6c8555186a304388020406bed90aaa30d460c31004080c3d6ccaa3115408d0200080de9ca42aa8c351822c6800203ebaa90aaa30d460c90e00080bf298aaa30d4608b0204000de9ca42aa8c351822c6810003ebaa90aaa30d460c90e04000d7dd4b55461a901a22008101f5d5d919aa30d440d80e04080deca5a3414d082c0000003dd6c2d1a0a684160008001bd72968d053420b000008017574168d853500b0004080decad44682a10c580000406f5d89a3414c882c08000006fa889a32c44b02c0800203eb5988e115418b0000000facacc4708aa0c580020007d4ca5a38355082c08000007a6085a33455302c08100037b2b511a0a843160000101af96b511a22243160040101bd72a68d053220b0200000deb56268d0d1220b10040001f590268da542c0b0200080fad84c0d19622989220081018535c08b2d5420b0000080bf525ca8b0d1420b0004080e299584716aa105810000061ead1d4602a90c6810200071599584716aa10581000406bea263a8c11141c30220080dee71aa8c055218b0200008deef1aa8c055218b0220000c3959c411862b4316200c001eeaec2a5056418b0200000d7d6ec29d053420b0200001e336628e8a9d046810000061f36628e8a9d0468100000ef597614e829a10581020007ba96ec29d053420b0220001fabb194f02aa10581000000d59159ad42aa805810200061db3147454e823408000038c5b3147454e823440000077acba8a94152062c40100037b8db114e829b1250802000ef5d89a34344882c08000007d6089a32c44b02c08100037ae98d4a1ac815204000003ea4468db114c0b0200000c2a6488d1b62298322c00001bd721aec41a881160408001bd66c68d0d1420b0200000faaa4d8d1a1a284522c00001bd64d8d1a1a284160408001bdc9936346868a10599020006f5ea535286a404588020007b9189a34346882c08000037a5ab13468689105a9000006f5130346588a60588020005fb2a4c0d1962298172408001bd6caa9c113808b0200000bf52caaa1054818b0204000d7d8dc55320a6448604400037e2d995320a6841604000038554b32a6414d083458000006a8b6654c829a1038802000ef5665995320a68416340800185ca96cca99053420e9204001deb98ba9c115408b0204000deb45d8d0aa404581000006f4e78ba9c115408b1a00000bf5263a8c111418b0204000fafb898ea30445072438100037a5b2aa7044e022c4000006fc726554e089c0458d000006bd46e2a9905322490220001bf668b2aa84152062e4810002fc64acb881510a2c0810002fca5313b844d822c0810002fca1713b844e822c0810003eaca94c4ee113608b3204000bf1cac2e2053628b0220000bbea6570b8814d0a664810002ef8ab0b8814d8a2c0810003ddf355c4e105322c90e04000bf548cae2153608b0204000c29ce1703aac4d022c68100030a6bc61703aac4d021ccc900030e523438614d8a2c08800030f9351d4e1053228d9204000
private def guide4_2 : Nat := 0x11080000000000000000000800020000405003c003cf0f3c04f3c00840000000000000000000040000040001000020000000000a02800007879e7878279e01000000000000000000000130000000000000000000000000000000013000000000000000000000000000540004c0f3c0000005000003c3cf3c0084228001a0006001800160421a5800000001a001a00058200016042cb2c2cb2cb0b2cb0b04b2c0088400000000000000000000000000000000001000040001000400000041004000020000000000000000000000000000000a780a1e02a80000a00000078000000000000000000000000000001e1e09e780480000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000080000000000d550555021508540802000080000000000000000000000000155400014000140000000002f3cf008400000000000000004c400000c010b00008420000000000000000000000000003400534d00d00000000d34034000080400010002100048d080204200021596596159658560965800
private def word4_3 : Nat := 0x6b508a96622c1900000001aaa2545988b06400000006b888a96624c1900000001ad422a5988b06400000037b0ead105a42130000000fac3ab4416908c400000037a8cad105a62230000000de9c656882d210981000007d4a32b4416988c408000037b0bad105a420b0000000fac2eb4416908a40000003ea6175a20b484320400001bd4a3ad105a22490200000fac37344169094400000030b4c0d166a420700000001f2ae668831114381000007b8ba6068b3121688100000fd4dd0b54169084c0800003eae175a20b484920000003f585d6882d212480000007d558d3a4168892408000037a9475a20b444920400001bd2e175a20b484920400003bd30bad105a42490200000debb1a7482d110581000007d4c2eb44169086408000037a9475a20b44492040000035c9cb1106221870200000f7666b86260c485321c00001f56a3ad105a224902000001aeaac69d20b4440f2400001bd6a3ad105a22490200000faea6175a20b484a324000017e86a7082d314c80000005fa989c20b4c5160000001eea627082d315480000007b8d313841698a640800003dc6989c20b4c59204000018566054d3120c380000000d5995420d4830e0000001f566054d3120f08000000719c55a841688a3408000038cdaa1430b445160400001ee7546a105a22c90200000d7b4d50a185a22d10204000
private def guide4_3 : Nat := 0x1242738a80005858503000b0e1021085965859604216596165810b0cb2c196596021965801242738000000000aaa2a2a0a8a82a02a00a8000002828a00e000aa0e38028a1a380380001410003000c0043000c000e1021085965859658108596585965810b0cb2c196596585821965800
private def word4_4 : Nat := 0x185d590a38ea40a30000002f85d290d476240b20200002c2e86868b35210580000010b8c34468ba5280c8100001616cb588ab2d444311004002c2bae02997521118000040615c760299ad21118100400615c7414cba9082c00002030ae4a414dd29084c0801003eaf5760299ad211881042000f9d10a8dca910c80800003d0f58546ce48554040000185d250546ea8887008080018576108b66a42230200000fae9290a375440b10404000bb90cd45c35281181000006159b022dd45084c08000030af136045ba8a109a3000000ba92c545c68a814820200061599422dd45082c08000030af132845ba8a105a3000006bf136045ba8a10c82020006a1ea4d8116ea284348c08001f53ab20c511a8352000010585c68a614dd2940c410002230b1c34351d89022c0000223eb4e36068ba5210c880004161eed650ca86c498620410811f07a88546e548870040000435784a556ea888168000011c6d2ca0a8dd5110e010100235ef58422d9a908a4080000b0a8ca0c45b35281490020016bceac84643520d481000017d4e7488542aa0cc8100001615e3283116cd4a0328c000058565c3428dd51022c08800830a5b342726a9022c400000b0b8bd0d0a3754408b52000021aa34d111ae229832200800585ddc94389d2e2441a4604008faea2c29874246380400080f8396029d62a460b0200400e3696c0538e5488700808801f5c6c20b4d1a84520800101f5d2d84271ca902c410110035f8d30169aa508a410002030f6ba427254d024c0801003e0f536109d66a421a4600080c2b329813ae5481168040101852d9a1393548116200010185674a604eb952045aa00040615926509c72a408b0220800f81cecb084e395204d23100407c3114c2eba5281c0202000719906c2d3a8a81508020000f8da442d354a80d01100007d5a36910b4d52a016c440001afc6980b4d528452080800146b5834b5116a0320808001a87a9a602d354a10d23020007d4d6452d4a8a8058110000615e36980b4d5284168c40001854f18682d354a1059a020007d5df71a602d354a10ca6160007d5cd6028362a46380200402def37414ab1989304c4104023ea6eac84643520dc01001017d74b698146e548132080841170b633428e5690268080082350d52e98132cd4841cc400111b8a4b34442b11264c82104027d73b9db0356189a207312004471aeb582d48ab44380208008e36918a6b5156883420080218578ca2c31376244313404008f71bab20c511a83700420005bdd333418a5450670401000beb9192910d4d42981cc40801185676a6c11376240873240008e32ae6b0571aa63488388c98011c6bad60b522ad10e008210007ccd34468ba5280d1002200615e32ca0b51d8910c4d011003eba5ac86a455a05c0202100615d2650d472a408b1010800fab3a58686a3b120549a021006f4fda1b0355d890264b080203ea7b3a59486a3b1204e23262000d4c75d05392a688380880111c674caec0538e2a88709809011f5b19aa30d4408b0000002c2bd0d0d166a420b0000082c3dc5d0d48ab408b0200002a31d2161a34b484260410011a83a485868d2d213101044045ddbd4a8c4290a8c1000002efcc74a8c3290a4c1010002eedd8546222851608000003545885476348816401000035b4b10a8ec69102d0100403dd9c35160b4841608000018579d21472b48126041000146c5c6428eb51028c1100203dd8972a2c345088c10100030b8d8116ea28416080000185789b022dd45082d18000028d897022eb45084c10100030bee25c08bad1420b6404000a366e108ba5a420b0400080faea5c35160b484162c00001465997022eb45084c40202030aae2e108ba5a420b3404000d7d5bb2e045d68a1309a040407d73729ad054a105a0000015c1994429862a460b4008010d7ad6329d0d1420b1000002f822e0a530c548c16401001035b4d8194e5712205a0200847d7c70d4603520c582000017d54ee1a8c06a418b2008002f73d2c66a30189062d00202430af7a604eb952045a0040015ded6658d051a0458100001615e3e98132cd484462c00005ee7b98ea30445062c802000a8cd63cc6119622834668080057732b32c6828d022c400020b0af1f0d09966a420b1600002fad9a9af2703890264401040b0a8e2dca118654830e6808011af6b1bcc611962283c2680880577bdd30b41168516801000035aa30616aa2d402d01004006ab82e16ab45402d00200006a7d0e174ba9402c80200006bf1f4385d2ea503116080001aab0170b55a2a016804020177f9d30b41168516084000177b8f74c2d045a1548b040000d558c185aa8b500b2020100a37c7d05c2d568a8188b042006159d4c05a6a942231004100f76ae1a5a08b420b04040001bfd6b8696822d081d5010003dcae70d2d045a10590020805195ddb8416aa2d088cd020203ea7b32968545082c08200028d71f0b05aad142231608000fade6c2e968345082c9820003517b98c2c16ab4508c838b0002ee6c70d2d045a105810420051ae33c2c16ab45088c58804030af196105a68d42071620000d45ee62e105aa8b422a0e2c000a37c6f8582d568a1098b100806a3777190b05aad14232862c400faeb6b85d40a68470080800577ca7ac16a455a205a0104017d4aaec3150a1418b0220002b833661296a395221c0b020017d7e6dca6542a28316088082035c8cb6305a954688466809011f5ba68cd3104620dc02080416a2cccca62111419c0404002d7ad6685d2a050a0d88e020016a2e8d994c422283380810111af5ae96174a814283623810111bdb9ee650d472a40990e20002b82f6e2e3a0a86c483348c38011af3f434bd5a8146813238090057eceea5d85d2a050a0cd610e4047d7575c2ea05342380408080fad2cd71aa23481160840101c645d6252d472a441a4604400de97b38e9750a8a10993102000f6e791b182d4aa344232668400d45d0c75a8234813808101014629d90bae209c408e62080801a9ae92e571089a04399042005f8f7acb19ad40a3409a461c400bf1ce9d4bd5a814681164ce020035dd9a8eb19ad40a3408786e0d00b859ab3656828d027008804086a99a69b1d8844d021dc08200b0ef554d76029c71544314638808d469ab32c6828d0270201040b5077b2972b8844d02d0708020b8cab3a5a63b1a0d4408e6254402
private def guide4_4 : Nat := 0x2a210849090000400008424240001000021080000000000000002109000040000842100000000000000004210000000000000001000004001010001090000440100000024000081080800240000810808002404000b002a4141c100410040c00021090a90000400004001000001040040000210a90000400004001000001040040000210a8000000000080000808020202000215220080000040884021010100054084040054021501400150821021001502085408500000
private def word4_5 : Nat := 0xd44ba345a88816000000185358ad46aa04580000000ba88ec68b51102c08000035e6b82225c48532040000035b0476345a888262008001c57631912ea42230000080c2b3588d46aa04580000405fad11d8d16a22118100200614b8e8a8975210981002000d54a23b1a2d444134004400dec0ee50b89104c00000006b0477285d48826000800185ae02997521058000000615d7014cba9084c08000030b1d08b2ea420b0000000bf4ac45596a220580020007d4c7422cba9086408000005d6c62a8cb51104c40100035e66ad185c4856204000002eb287542e244190200000c2d9287542e244311004000bf581dca171220981000000fac11dca17522098140000614d7022cba9088c08000030acba2271d481260400001f5b8d7022cba908c438000030a63a1165d4841604000003552b11565a8884620080018564ba2271d481260440001f5b8c7422cba908643800003506b81d9532e244380e04000e2b398aa475204980000406161398aa47520458002400615d642b2355022c00002030acd642b2355022c08020030acba2a91d4811600001018584ba2a91d4811600088018564ba2a91d48126040080185309745523a9022c40120030e752ca919485260400001ee3716548ca42990200000c3d3a96548ca42931004000a33ac82a4652149810000051a9ac82a46521459002000518d641523290a2c08000028c6b20a91948526040000146ccd641523290a4cc8000028c6b20a919485160400001c636b20a9194851604400014666b20a919485262008001ee78d641523290a6458000035f5e3590548ca42993404000e353717948ea40a30200800e352757548ea40930200400e298f1aea91d4814620090018564ba2a91d4810e040100185331745523a9021c80140038d4d642b2355021c08040030acd642b2355021c0802003ea9e7590ac8d540b11c00080e3525d1548ea40870200400e3538ba2a91d4810e044200185709745523a9021c4012003ea5e65d1548ea40991c00080faf7a12e8aa47520588e0220071adc5ab2355024c08000028cf175391d4811604000018567175391d48126044000146b4b09c8ea408b0200000a3594b09c8ea408b0240000e35ac85646aa0458100000615d642b2355024c08000030a53ac85646aa04999000006159a584e475204581100006159ac272355022c08000030a8ba584e4752045990000061593584e46aa04981100006bd1d2961391d4813268080003eaa865391d4884604800017e68565391aa884604400014636e653919485260440001f0a5ca194e475221c0b0200071acac85646aa0438140000614cac85646aa04390020007d53d2b21591aa816238080018550d61391aa810e2008001af374a584e47520548e020007d4dd0d61391aa81323808001f539a36961391d481328ce0001f572b14a2d542190000080dec9438ae2e244130004400a33ae029975210580000406a1b163a81612309810020061647422cba9082c0001002fc9d622acb51102c0080203ea5c7422cba9086440002006ad58c55196a2209811020051ad11c54b8910640800003dc6e8e1c5c4853220000003dd350e2a5c488322008001af36310a2d4429902000001f5823d152ea441302200001750e589971220581000007d597454e3a9026408000030a6b0e589971220c8700000518d7042cb890a2c40000005d6872c4cb89102c08800037ba17454e3a9026440100028c8bae08597121459900000614d74396265c488321c400002eae88e2a5c488620400801f0ee50c2a5848c32200010187b5ca1d50b8910c40881003ea5cac528b55086408008006a64a1c57171221884022006bebae045975211484000407d5d2e889c75204c81001005fb52c396265c488467000101bd323a1165d4841a04008002eab5622acb5110a408808037ba52e889c75204c88021006151ae3a1165d4841670001017eb8d61cb132e244233820080c3da2352975220c8100000518cb9a84b510a2c08000030ba511a94ba9106440100030a6c60ba5d48416040000035528713a5c4881640080003ea1caa32ea440b0200000fab2e855c79204c8100000614e62c6a62d544190e00000d7db18aa32d4440b0220000c2a3584e46aa0458800000614a76305d2ea420b1a00000fab26b11a8d5409902200001a9ae6a2274b89106438800030ead0e274b8910a480100030fa8ae568b5110a440100005cd162a2e345406408800006ab3f4389d2e244233220000a31a1caa32ea44290804000fab85d0ab8f240990210000e32ce8b1d88b5510711810003dda1ac46a35502344010003ea73b630992ea420d4620000c2954cac264b55082ce010003eabea60ae568b51101dc0d00038d5dc5a963a9024c08010038a5d39a963a9022c40002038d63b8b52c752049811020071a9a5852c75204381002006159b590a38ea40870240400a35b590a38ea40870200400c2b25d0a38ea40930200400d7fb9d6428e3a9026470002030ba1a5852c75204388022006159a5852c75204581002006e0eae9614b1d4811c2c00101f5f297428e3a9026440108035fee8eb21471d4813238401002e70334c7194a82604400002ec4174c51a2a8162008001af33174c51a2863204400002e78c05d31468aa0599100005c0cac831c6521470102000518aac831c65214581200006bfad2b20c71948532380800146d2960c51a28516200800146ccca5831468a1458d100007b9e32960c51a285321c4000146f9d86960c51a2851670c80003eab50ca963a9108c09010028c6faf151c68a145812020071a972d60a8e3a910e038110006a9d81ab0b55106440002030ab382b56171220c90100406bebae029975210c84000400dedd588ab2d444190220200dea26b09c8d5408d1000800d4265895aa0b09182ce0002037b892e889c75204a88104000d5576c0ea70b89103498820028d7072c4cb89106408800006b6963546329406480800006b7bc23b1a2d444133220000a31a1cb132e244190804000fae86b15a8d5408d10040001adce88ec68b51103498800035e73d5c1112e242992a200001f1af596072a2d4441c0e64000fac6694c329082c0000003dc6334a619484160000101ee761c530ca420b0200000d798cd29865210580000406bcc6694c329082c0010002fd4c6694c329082c0020202eee1d4a61d2841604000017ea6c38a619484160808001af76334a619484320410001af72c6694c32909440880402fcf586261c28546040000177718354ae2440b0200000c2e81d3548ea44290404000faa31d3530e942190404000a35ac5654b1ac885208090002eb19aa30d440870200000bf5b19aa30d440a30200100c2b2e0a8d6521038100000617e719154ae240a30e00000a3690e153ae2408b0400080deb30d7510ea420b0208000dee8e1aea21d484460840101bd70cba261d481160410001f5bd99744c3a9022c3800003ebf398cb130e240aa0e04000bf334b96261c481260440201f5f9c2e589871204d07020007d7776172c4c38902e21820203dce635381c481260400001bd73435381d481260400201f57a1a9c0ea408b0200000dee9a1a9c0ea40930404000d7b85d4e071204581000005f9d85d4e071204581000806bdc31d4e075204c81040005f9d30ba9c0e240930208400f7585d4e071204581000005fad85d4e071204581000805fac85d4e071204982020007d54b0ba9c0e2408b2004100f7394e4e071204581000006174d484e46aa045820004051b4b884e46aa04982000407d75729c9c0e240931600000d797a4a7270389024cd0002030ba6a4272355022c1010003eaccb9381d481160400001f53dd872703a9022c98000038ba1d42723a9024c10100035e5e929c9c0e240933404000bf3b0ba9c0e2408b0208000faba6175381c4811604108017e70c75381d481160400201f535c2ea70389022c58000035e8e90ba9c0e2408b3400080deba4d79381c481260410801f539c85d4e071204d0b020007d4e72c2ea7038903605810402fc640ca72b89104c10100007ab48194e571221190040405f9e1a94e475221181040006f4ca195646aa20982020000fb1730a5391d488642c080017e76505399c4881604100017e688aca72355108c0880402fc54b194e068a149811008051a972065395c488342c08001a8a5e90329cae2443816080801abb29c9c0e240870208000c2e93521391aa810e090010185d25c4272355021c11002035eee929c9c0e240931c04000bbbbac94e4e07120588e040400fb532e4e0752043820200071af76c39381d4814c2c08001af77594e4e07120498e020007d4ba6c94e4e07120499c460000fb5263a9c0ea40870404400d79fa42ea70389022c70100035e7e96175381c481523808201af3f5b0ba9c0e240991c04100fad39590ba9c0e2408b384c000fa9fb1b2175381c481343b08101ee75c2a30d1429a0200000d7d35c2ab0ca42190400080bf3d294e068a14d01000006174a1952c75220c82020006f558ca74345082c40000037a8d8ca74345082c40002037a8caca74345082c41000030af11598d46aa20c81100807d5d85a343a9082c08000037af585a343a9082c0800403eb8ca5d28355086410100037ba394ba506aa10982100405dcc66a2c3a9082c0800002fd5c66a8c351022c1000203eb59b1a3434508641000203eaf994b4706aa10593000007d5d2e52d1c1aa8416580010185d21614b5a8811608080018566308dad1420b0200000c2fce1614b5a881161c00001f0d4d9a341aa81380808001f5b9c94e4e071204d07020006bec85d4e071204588020006f6970d7620d4408b0420080c3e66568c0d1428d0400400bf1ae175381c481162c00001c645986b5086a21470b000405ded863b1a0d440991008080fa9ac98ec68351022c9880003ebbb32175381c481350c40101f0b65653a1948438080800037b4d0ca723a910c40880402ee6474a8c3290aa408200028d890e52ab45406410100038d8b9432a58ea441a4604000bba95c2a30d1428b10040001a996305475a888520808801f5b61ae568351026440202030e8db2b29d0ca420d3404000bf62e41598d46aa2118b20200518d8cd45875210682020006bf4b19aa30d440a90804100d7e34d8e941a284321008201c67cd94ba506aa10713020007c0f774a5d28355087118104028d498ee28345083410100030a7390bba20d4408e4604000e31ee1b3468355023898100006b7b86d872703a9021c3b800038b7332ba5068a10682100400d4d76175381c4810e2c40001c53ae70d7620d4408e4620080c29cec31d8d06a204713100406a3e66c31d8d06a204e07160000d7565530ba9c0e2408786e0400173c19a638ca540b02080001f58c334c7194a82608401002e78174c51a2a8160410001afa7174c41a28632080800185f9905d31468aa0d0b020000bb660ba628d1540b1008080debd99a620cc431310200001f6a606698e329502c5880003ea63c5d31068a18d01100400fb52a06698e329502c5901002e066ac831c6521470102080518eac831c652145810400051bad2b20c719485163808001462b56418e3290a2c09004035f97ceb20c719485323810101463a960c51a285160410001777bca6331068a1458e020006a3e66560c45a885341c08001c658d2b3a0c719485164ce00017e725319883450a2c40104038cf9ae98cc41a2851c2c40101b83998e83116a21470b0200051b7362ac831c6521458b38000719735ca59883310a3898802028d91eb4ac831c652145d11c20061f534c6a50ea40a50404400c3ea4d8ec41aa812a0808801f5f9cb297620d440b80e04100deef298d4a1d4811608401018745cb0d7620d4408e5204100f71fb43abb106a204596100407d5ea8cb297620d4408b1cc4400c2bd29614b1d481161010101a8fad719aa30d4409c0e08080c2d397ce335461a8811cc47010185f9db19aa30d4408e0e044001afd4a96335461a8810e38c880170c6ad6e719aa30d4409cc238580a3620b85aad1501904040001ae36b10a65d4a0320808801f564b96261c481340440001f53d9ac429975280593100007d69663b1a0d4409a20200801e9f8dac42997528099a0220051ad919a530ca42150404400d43a63b1a0d4409c0208000c2dc6c2e96834508389810002e16d31d8d06a204e0802080616e31c2e968345083898802006b71b19a530ca42073220000d47ce5319a530ca421c0e2c0001adc6c85d2d068a10399104006a3772990ba5a0d1421c864c400
private def guide4_5 : Nat := 0x2a0400300001000c000248400000000000000000000000484000000000000000000000000000000000000040000000000000004000010004040004200000000000000000000000000000000000002000000000000000200000800202000200000000000000020000080020200080d000340900004401000000240000810808002b2c00a91000100000c00004003000440001000000c000242a0000000000000000000000000002000000000200008080200800021500000000000000000000000000010000000001000040401004000150000000000100001010040404001500040400546840151a14000548802000001022100840404001565800
private def word4_6 : Nat := 0x6a2b94a2d5501300000001ab83550c69106400000028d4476345a8883204000002e11d8516a2a0580000000b888ec28b51504c00002030ae514c32a41930000000bf5c258d16aa2098100000615d829462a831600000002ea23b1a2d4440b0200000fa9760a518aa0cc80000400d6c11d8d16a220988000406f58ae528b55408c00000406adc17286348826000001187b4572b45a8886204000118596306a2d542070000020de962b94a2d550230000090c2b7284619520c380000085c2cc250d16823118100008615bb0528c55061c0000022fcd895ca8b51108c08000230a5b94230ca9064c00002206aa511d8d16a2209a0000447d758c2a4b55086400000086af072a25d4a0160000021856ec151332418b0000008c299630992ea420b0200008e2b7a04699520c980000045fad81d4e1712209810000451a58c444bc90a2c00100035f3076225c4a8260008001468ec151332418b0004000fab9607152ea440b0220000fac728a899520cc80020000d5cd438a9712209811000071acb185496aa10380020100fabc1ca8975281180020086163760a899920c38002004614c9630992ea42070280008c2c6e515132a4193000400817556075385c488460480011f5d630a92d5421900000021abc1ca8975280580000080d5876544ba9402c00000230a658c2a4b55082c08000206adca1d50b89104c08000206f6c0e2a5d48832040000037ba87152e244190200000a31b1888979214581000006bce0ec44b89504c08000005c4396225c4a8160400001852ec161315418b0200000deeeec0e2a5d488166400001f52e515132a419902000001afaf50e2a5c488322c00001c52f4aea25d48446040001187ae50ea85c4886204000118532c61525aa840e0400040352f072a25d4a0460400021bd2c3b2a25d4a0460400011852dd814262a830e0400011854ccb185496aa1118d00004614b728a899520c98100004614d6e50ea85c488621c0001185d1d4619520c980000006f5cd518654833200000002e75888b2ea50190200000c2eac230c55062c00000030a6c611865483260000101857284619520c98000000615d7022cba9084c08000030aec08d332418b00000001ab12baa175220581000007d4b94230ca9066400002006b6072c4cb89104c40002028d0475a8634886200080002e8e0b9331a44190004000c2b5588ab2d444310220000bf411dca175221180020006163b184619520d18002400616394230ca9064c00100030ad57022cba9088c09000030b1d811a66483160008001bd784aea85d4884604400018585ca1186548326000880035b6072c4cb89104d00802030ba3a5432a41930000000ded6214cba9402c00000005ceb10a65d4a032040000185d582a19920c58000000614d8c150ca9064c00002030b5c0532ea420b0000000c2bae029975210981000005f8d6214cba9402c00002030aec60aa5d48416040000035b2315465a8882620001002eb057542e244310200000c3d12baa175221481000006149b032a1952618880004051a88eb50c6910c408000030f43b2a65c48852040000146ac4aa331a44190200000c2aac3b2a65c488328c0000187a23d542ea44290200000c2936305432a41a30200800c29ae02997521118100000614b94150ca9064c0800003eb71ae029975211887000006bec0eca997122118100200614bb0154cc9062c0800003d06bd05099612314870000061497282a19520c981002006a0d703b2a65c488701c001018596308c32a41930004000a35ae04597521058002000614aae045975210581200005fad6222cba9402c00100006ad462a8cb51104c08800028c74ad185e4852604000002e36068c32a4c190200000c29b184619520c98100000614d7022cba9082c08000030a5ca118654832604000018554d7022cba9084cc800002fc6b11165d4a0160400001f52e508c32a419902000001aaae315465a888322c0000146534ad185e4854640080018532c0d18654986220080018552c6118654834640080014636b81165d4840e80080018551ca118654830e4008001f0d4dae04597521190d020000f8dac44597528118802000614c7284619520c98802000614d72315465a888701c08001bdd4388d2ea50130000008f737354619520cc80000040d7415c4e9712209880000461658c234ba9081c00000237a750e234ba9404c00002230adca11865483260000010356c58e2a5c488260400011856ec14a315418b0000008f838257102c246871000008fa96e508c32a419900000881ae94396265c4882620001118582b9562e244190004000174706a998d220c801000051ac0e589971220c88020000d608ec58ba9102c00100006b208ec58ba9104c0080203eb1ca298654833200080003574396265c48826044000185eec14a315418b00200001ad823b1a2d4440b1004000fac2e514c32a419900044001ab9350e2a5c488262040101bdd438552ea50130000008dedac429975280580000040d5dac429975280c810000461658c154ba9081c00000237a750e154ba9404c00002230b6b80a65d4840e00000103574395465d488260400011bd36b10a65d4a016000011185d2c60aa5d4840e200001035d2c62a8cb51104c40002228d688e2a5c488320400001f5d607152ea440b10000001ee9a87152e244191000080c29c1ca8975280c81000000ba87654cb89102c08000006b5c1aa66348832200000035d5872c4cb89102cc8000007d447a2a5d4881604000002e27076225c4a81640001002ea1cb132e2440b0200000fa9728a899520cc8100000614d61cb132e244190e00000175a1cb132e2440b0200400c2a760b098aa0c588000006f6e7a0b132ea440d1600000dee2e515132a41991000080c29ae872c4cb89106438010005d5d11c54b8910c40800023e1e895d40b0918a4400000b0b63943aa1712218880004451ac15cca9712218810000451ad6255198d220c81000046f6e703b2a65c48846640001187ba8711a5d4a032000801146b6b81165d4840e0008011852ad7022cba9081c09000235f6d6222cba9403400100206ad58c55196a22098110004614bd634716aa10981000046f73a2352975220988000046f4ea1c4697528098100004614dae04597521038100004614b7284619520c98100004617536b81165d484263400011bd36b11165d4a0160400011f52dca118654833204000103535d8c55196a220c870000461eea239516aa20c81100000dedb039516a220c81100000bb411d8516a2a059002000718cae08597121438802000614c728a619520c988020006159d288e545aa883238080002e38396165c4a8160440001f53dca298654833204400003535db039516a220c871000071b57ac74a2d542232004008c2d8e50ec45a8886220080114694389d2e244190004000bf28c55196a22058010000519ca1c4e971220c811000061ed8c174ba9082c0010002fd250e274b89104c00802006b0395465d488160008000356858d4c5aa882604400018586b80ca65483160008801c6d6c60ba5d4841620080017e7ac0ea70b89104c08810030f688d4a5d488320400001bd5286a52d4440b1000000c29b446a132a4c190200400c29a1c4c975280c81000005f9462a8cb51102c40000005c9c1538626883220000003554d0e264ba9402cc8000028c6c61325d4841604000003526871325d4a01640001003ea1caa32ea440b0200000fa97285499920cc8100000614e62c7622d544190e00000c2d35c0a132a418b1000080c2a7605098aa0c588000006f6e3630992ea420d1600000faa2ec0a1315419910000801a9ae6a2274b89106438010006a9d81ab0b55104c40000230ab582b56171220c90002010d4dac445975280c810000451ad6255198d220c81000046155705713a5c488324c000103d05c7562aa80580000007b8c15a2e14a8160000001773888eaa53500b0200000f71a5c6882d214d01000000bb5a4468b35280c82020007d5c2f3a8155082c0000203ea6bcd411a408b0000000fa985e7502aa10581000006bd9af350469022c00002038a64383aa94d082c0801002ef4bd5a825481160008001af719aca053420b0200000bf5319aca053420b0404000d7d70bad105a42190400080d7d8e175a20b484920880101f5ae1b9a11340a30000002dc56450a4212ac580000017badc5cad06a205481000016bed35cad06a204c810000151ae82970a8554c310208008c3bd6111a65442a30000082c2e668aa43520c3800000161eca668d06aa05281000016166668aa43520c5800004161e9d4b11a8d540a30200402c3da657510ca420d0004002deba6574a0d1420b0200002de9b63a5d40a6841605000057ea698ec68351024c080100b5ecbae1b0a05441e11004802fad8cd4603120c580000015fad70d4582d210580020016f5c66a2c1a9084c000000b5f6ba728c4690264001000beae335462a8811600000058539c22a74b484160400005bd75d39462348126040000585d0b0d5a5a420b0000002c29d0b0d5a5a420b0004002bf186c6a10ca428b0200002bf5b5c35160b484262008005bd78bc14b1d481320400005afb6b86a2c1690944401000aeee3a5a80c4852604000017771d2d406242930200000bf38c16a6b1220581000000d590e9764a9a20581040000b9ca0b51d89106808000030ac8acb52569106408200028ceb21990a685160400001467ab21990a685160410001877290cc66242930200000c3e9a90cc85a42930404000e31ce866429a14581000007d59733544a9022c08000038d71ce866429a14593000005199d0356c69024c08000028cf19a86633121498b00000518d6433214d0a2c08000028da56433214d0a2c10100030fa970396c4d022c10100028cb1ac866429a1458b0000051aad2b21990a685166808001f574d71aa234813204100014658ca43319890a2c980000350f19a90cc85a429a8604000debaec35305a42230200002fabaec35305a42310200002bbdb1d35406241990200002deb35ca6a60b484460440005f576565aa0b4843204000042eb7310a8ec6910c440100087d6c66a30189061c08000087d6d70d4582d2103a0020015f9b8cdc98b1204981000015f95af1aa311a40a32004002c3d719aa315440a50200002c29ce1153a5a42070200002c2dc738454e969088c680000afd6386c4c569024c080000b7bf3af1aa311a40b10e00002bf3d0bad115a420b0200002deb359b2a6234814604400043566995d44329081c401000b7af1a657510ca420b1a00002d7afad70d4582d211496020015f9ca757540e240931004002fafce9d5d503890264380000bebb9b5c35160b484710c080057eacc45831214980000005deb0622e969404c00100006a19853aca500b00000001ab0cc29d65280981000005fab30a61948516000000035219853aca500b0004000f73acc29865214d0100000519c0cc29d65280c81040007d6335160d48416000000177b59ca312a408b0004000d7b94e4582d2109800004051a98c851d6a204580024007b8c6694c329082c0000203dcec38a619484160400001ee72334a619484160401001f58cd29865210580000007b8c6694c329082c00100035ee334a6194842604000017e76334a619484260410001af319a530ca420b0000080bf5319a530ca420b0008080bbb87529874a10581000005fa9b0e29865210582020006bdc8cd29865210981002006bdd919a530ca42510208400f73ae189831215501000007d6b761a982d211882000407d5d70e4c1a9084c0800003eaebb0d4c16908c40820003eae3a6a60d4841604000002ed3405575a888520808001a8d6304275848c3208001018566560c4e3a910c408210035eeb33261c481260400001f57ab31561a881620410001ee35c3130e142aa0200000bbd621a9d8d220981000007d4d79c3530ca42134600000fa98e9a9874a10581000000b8cac189c7522148202000518d62151d8d220c82020007d4a71d3530e9420b26000001722e560c4e3a9106918100006ae335160d4840e0400001bd72c3a261d48146041000185ce52116caa842608001017ea6466a8c351024c1200202fd6466a8c351028c10002030a5c22a74b4840e0400001f5bdd8744c3a9028c3800002fd9b86c4c569024c1000203ebf3919aa30d440b20e000801758cdc9871204381000005fad8cd5186a205182020005fad78d5188d204982020007d7d719b930e240930e00000fafcec66a8c35102c838100030ae43454d9a9081c08010030b8ba6055b2aa11182100405f9d2e551895204582020007d7765caa312a408b0e00000fafce632c4c38902a838100030fa936051b8aa04982022007c3eacd8146e2a81341c00101f5ddd85cb130e240b88608080bf3c2151d79220981000005ddbd4a8c1510a4c0800002fccc74a8c1510a4c1010002eedd85460b4851604000002ed2305475a888320808001f5761c8b0ea420b0200000bf3b19aa30d440930208000f712e545868a10581000006bd972a2c345084c0800003eaa92e545868a1098b000007d692e545868a10582020006159b022f345082c08000030af1d604596aa10593000005fa92e545868a10982020006beac4b95161a2842668080017ea4b95161a284160808001af665c8b0d1420b0200000faaa4cb9161a284162c00001afa4b95161a284320808001f5dd92e545868a10d43020000b99c0c45d79281881040005f8e2ec45868a15181040005f9e2ec45868a14981040007b9764bb1161a285642c080002ec4b11175a2a05208080002ec4b11175a2a03208080003dab12c445d68a8119a020005fa92e545868a11182020005fa92e545868a10982020007d7e64b95161a284641c0800185a4d81179a2840e080800146371d604596aa1118e020006bd7d4b95161a284263808001f5bcc58b95161a284268ce0001bda4cb9161a284160808001f5b9932e45868a11507020007d7e34b95161a284341c08001f5faea4b95161a28417c038001f5b2968d05a42190000002c2c74168c86a4c1900040021ac0cc29d6528058000001519c0cc29d65280c81000017d642eb44169082c00000206a682e346969402c0010023eae972a8c3a9022c08000230a6ba0b46435260c81100016f6c66a30189062c000000afd2c66a30189062c001000b5f2c66a301890664000020afd638cd4603120c980040445f8c8cd2a0a520c580000416f5db0b2a865210581000015f9cb19a530ca42130200402ded85d6882d210580000015f8d85d6882d210580020016bdc2e551875204c81000016f4cb2bc8c06241931004002d7b90bad105a420b0000088bf572175a20b484160010111f56cdcd4a1a881160400011bd36c66a30189062c088000afc672f55186a204590000446bec76335180c483a22008805f575c2d506a420b0200000d4662c2d074246190400080fab9596a82d210d010000051b41196a58d220c82020006f7cacb54169082c40000006ae870b8ac4d102c08800037ba4acb54169082c80010006babb016a395220c82100407b9d6632814d0a6808000030fad063359a9406410100007a4331ab8d4a0160400001ee65cad612a409a02000001a9ef031ab4b4a0164c000017eb598ca05342931000000fabb488d166a500b0220000fad863ad411a409a1004000bbdc6b31940a685322c00000355cea0c66b35280593100006bdc66b2814d082c0800002fd6c66b2814d082c10100035f5c66b2814d08641000202fd638cd65029a1098210040614b8c86ae35210381002006159703574a9022c08000030b998c86ae352105870000051993a06ad8d204981002005c3e2e621ab4b484341c00101af70bad105a420b0200000bf530bad105a420b0404000d7ba63ad411a40990208000fade6175a20b484164c00001f5f9985d6882d210d07020006bcc8cd65029a10581002005fad919aca053420b0404400d7da5cae2113408b1004000dedc6335940a684162c00001f5d4c8cd65029a10587100005ded663ad411a40991008080fade6466b2814d082c9801003ebb9b2335940a684350c08801f0b6b862a0c483580400005afadd70c4c1890ac4400020beaecacb541690864080000beb4d959aa03120d888020016f738e9aa03120c581000046f7671d354062418b0280008deb92565aa0b48416040101185a65941aa331261882100446bdd94ba5029a10c81000010d5cb4168c86a4c310404008d797598d606242a90200002d79ae995606241990200002c2ac68a5e561694065180000b7aec35d44169082c400000b0af506ba8c2d281481100015ddd85d9530e240990208008fa9ae17654c389022c98000206b995052e150aa98262d0001146b6335180c4831a0400005afd2c66a301890664200020b5ed6b19aa30d440b10220202a33b0bad105a420d0200002d7e36175a20b484521008005f5d29b1c543890264201000b0af1a6c7510ca420d2600002f82ccd9596a82d210e2302001615c6657540ea408d0208008debc6995d44329082c680000aeeeea5cb130e240990208208c29ce52e589871204713000446a3331d8cd4603120ce61022016a1e1614c3a1230c81000016f5d729ad029a10581000016f59aec29d05342130220002deb96329d06a420b02000081ae95c0539626883208080117eb9c3518254831604000057eb7466a30589064c088000afc7466a30589062c080000b5e7386a304a90664080000bebf3b19aa30d440990e000021aa35995320a6840e20080057e35995320a684160400005bd58d6654c829a1058d000015f91a5ca8b0d142131004002d7af8d6654c829a10c8e020015f9decea9c113408b0208008e35accb1a153408e0200008a31ceb3aa7044d0234580000afd672f55186a204590020047d7766b32a6414d086a18100235fa4acb881510a641010002fce4acb881510a2c1010003eaf1ce3a845502640820003dd9992b2e2054429a1604000bb995c2e2053428b1004000deea5d8ea113409a1004000bf1ced70b8814d0a4c5880002fd8d70b8814d0a2c10100035ef1703aac4d02640820003ddbb35c2e2053429a0e04000a33c630ecb1a408b0208000a375a52c3861690a2c7010003ddbb32b2e2054429a0e04000a32c6c54b0e185a428b2670000a332660eab13408b0220000c3afa63438614d0a2c70100030f4e31d2e2053428d3404000bf6a7435c2e2053428bb01c000c39ae8653b0d4a0524008005bd32c74d88151068c401000b0e6d761ad029a10a88020017d7e36bb0d6814d08e0381000b7a538e9b102a20c581400047c2daec35a053421c04040081f52e57014e589a20d23020046bf4ce1a8c12a41990804002d41f668cd460b120ce23020015fb5acca99053420b0804002d47c6d2e545868a10e070200161752beacca99053420d6238002c3d95996342a6811a0410011c539ca5eaa30d4408e26040081aeab535995320a6840ee218011af6ec29d053420b0200000f46a34298ac246190400080fabb194e8352105810000051b4c214ed71220c82020007d5cb194e835210581002006f59b194e83521058110000616994329c8ea44191008080d79b194e868a105810000061e9a194e475220c81040007d5b36278589022c08000028d58853b6268834040000170458d0a62b09182c9800003dda52e274389022c4010003ea9c053962688162000001f554d8ca74345082c58000007d6b80a72c4d106808800006a8bb4329c8ea440b2620000c2e76109d66a420b0400080c2e36109d66a420b0404000c2e8ec213acd48426084010146ce98132cd484160800101852e109da53420b0200000c2fc6c213acd484161c00001afadc353822681320800101f0f8bb084eb35210d07000406f5da664e871204581040006bcb32a6414d082c0800003ebeba664e871204587000006bdc31d4e095204c82020007d6e72539381c481341c080017eb0c2ea70389022c1011002ef4b32c6854d022c0801003ebab30ba9c0e2408b0e00400bf18cea9c113408b1004000faeacc2ea70389022c3880003eb8b3284e395204c82100407d7770c2ea70389026a1811003e1658cab01550670080000b7bbbb195602aa0c581002086f59d5c2a506a418b1004010c2a3ac14ab19893064801100aee6d66234189066408000086b4ba4350c35260c88020016f7566c5483120cc88000017d533290d430d498164c00011bda61ae274389026411000206b918c52d190aa98166480005afc6c2ea841510664201000b506332a841a90670080000b0af1b0baa1054418d2600002d7d9342e98854506640821013e0e332baa075204e0104004718f66474acc1a9083898100237b49c6b89d0e240990440404c2e54bb19a8c062418ea204410
private def guide4_6 : Nat := 0x52480000000000000000000000000012400000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000069a000000000000000000000000000000000000000001a00068000000000000000000000000000000000001a000000000000000000000000000000000001a69a059608000200005859658596580102001800022002000018000080060000880080000600012420000000000000000000000000000000000000000000000000000000024200000000000000000000000000000000000000000000000000000000000000200000000000000000000002000000008002020080800084000000000000000000000000000000000000000000000000000000000000000000000000000000006800a000069a01a00001000000000000000000000010000000040010100404001000000005a0011a1004684000400000000000000000000000000000000000000169a68122008000022008000002221800201800005659615965800
private def word4_7 : Nat := 0x51bdce230b485160000001eea7388c2d214c80000005dde35c461690a640800003ddab11185a42a90000000f752c4461690a640000003dce962230b485320400001ee7ab11185a42a90000080a33b84461690a2c0000003dc5d22170b485520400001776cd11185a42990000080f7394b11185a429902004001ab22e4e16940a400000006b486a985a50190000000c2b06ba8c2d281481000006f41baa70b4a04a000000035a197542ea80680000005f982eb46169409408000005cd91aa70b4a05200001017e77088c2d214680000006bcba422e1690aa40800002fcd917230b4a01a0000100354c175a30b4a01a80001018507755c2d28148000000616879530b4a032000000185743ca985a501902000001ab232ae16940a400000006b486a985a50190000000173a4354c2d280c81000007d4dcc4a61690ca40010003ea6962530b486320008001f566962530b486700408001f534b12a85d43290004000fa966894c2d218c80020007d59a5894c2d219c01020005f882f3aa175409400100006a6865d50baa01a0008000352a865d50baa01a0500000353487aa85d50290004000bf164654c2d280680020005f99a4354c2d2806a0020000d5919570b4a032000000035a4354c2d280c80000000b9d21aa6169406408000007a0dcab85a500d0000000ded0f2a6169405400000037ae879530b4a02a04000017e6c8cab85a500d0000080bf3b82861690a340000002fc5d21170b4851a04000002e6c8ca985a501900000801aa6c1a8b85a500d2000080bf635c461690a640000003dd4e71185a42990000000bb9c6b88c2d214c81000007bb562230b485520000001ee74b11185a42990000080f752c4461690a640000003dc6962230b4853204000014677088c2d214580000007b8eac4461690aa40800002eed9a2230b485320000101ee32962230b48532040080035a0bd542ea814800000061682d1b0b4a03200000018520d75185a50290200000bf6ac3461690a940000002fcc175a30b4a04a000010035a196ac2d280680000005f882eb4616940940800002fcee11185a428d0000000f71d5868c2d215481000005f9b22e4616940340000202fd582eb46169409440002030a0d6a985a50190000000c282f2a616940a400000030a6865d50baa032040000035a4354c2d281480000000b8d21aa6169406408000037a69ce530b486320400001f538d72985a43190200000fa9a5894c2d218c81000007d5d2c4a61690ca40800003ea6962530b486320400001f554d2c4a61690c6518000035ee962530b486520400001f52cd12985a43190200000faaa6962530b48632a400000357432ea85d50290200000171a4354c2d281481000005f8835aa616940940800002fcc179530b4a04a0400000353432ea85d500d02000001aac6865d50baa04a64000002e7486a985a50290200000bf1a4354c2d280681000000d5e3486a985a50291a000001a835aa6169406400000006b486a985a50190000000171a4354c2d280c81000005fb561430b4851a00000017e783ab185a501500000801a82eb46169403400000006a4175a30b4a02a04000003560bad185a500d0000080bf1d5850c2d214681000000d6b05d68c2d280a88000407bb561190b4855200000018562e45c2d280c8000000519d21170b485160000001ee6e908b85a42a90200000c2b06a2e169406400000030ad835170b4a0320400001ee2e911385a42a90004000bf17a885c2d214c8002000518ba442e1690a2c0010002fceba442e1690aa40880003dc5d22170b4853200080017e75d22170b4855204400017e2e911385a42a500040001e960dc9c2d281280020005f8ba422e1690a340010002fceba422e1690a9408800006a5835170b4a01a00080003575835170b4a04a0440001ee74845c2d21548000000615835170b4a032000000035645c9c2d281480000007b8ba422e1690aa408000030a5835170b4a0320400001ee6ee31385a42a90200000bbb7a989c2d214c81000007b9ba442e1690aa40800003dcdd22170b485320400001ee2e910b85a42a90200000a3174885c2d214581000007bb72e910b85a42a91600000f7174885c2d214c81000007b962e910b85a42995200000d7b77189c2d215481000000b9ba0d4e16940a40800002fcdd21170b4854a0400000356c1a8b85a50250200000173645c9c2d281481000005f8ba422e1690a340800003ddf174845c2d21548d000000d4b06a2e169403408000030b7160d45c2d28148d000005f8ba422e1690a340010002fc5835170b4a02a00080017e2c8ab385a500d0004000bf1ae908b85a42a50220000bf52c1a8b85a50151004000f7377151c2d214c8100000615b14aae16940640800002fcdd21170b4851a04000017e6c1a8b85a50150200000bf364559c2d280681000005f8ba422e1690a340800002fcb174845c2d21469900000518b06a2e169406408000030b7160d45c2d280c8d000007d742d5963481320000001bd3335658d204c80000007b9e85ab2c6902640800003eb8b0acb1a40a90000000fab7085658d204c80000407d5c215963481320000001f56e10acb1a40990200000e2b382b2c69022c0000003dcf1615963481520400001ee6630acb1a40990000080fab6e10acb1a40990200400bf4d0b5658d205480020007ba199d52c6902640010002fcf685ab2c6902a40880003eba1754b1a40990000000def39d52c6902a40000003dcf42ea963481320400001f5c58aa58d205480000007d5e84352c6902640000203eb8b0d4b1a40a90000000f753186a58d204c81000007b9e2c352c6902a40000203dd7161a963481520400001eea4c61a963481320400801eeba1754b1a40a90200000d7de73aa58d205481000007d6bd0baa58d205488000407d5e85d52c6902a408000035ef9cea963481520400001ee666754b1a40990200000fa9af42ea963481526400001ee96308c31a42990004000f74d584618d215480020007d4cb184618d215c01020007ba6ac230c690aa40010003dc658c230c690a644010002fc74ad1863485320400001773a568c31a42990200000f71b184618d214c81000007b8eac230c690aa40800003dc6c611863485320400001ee78d8c230c690a651800003dc75611863485520400001772e508c31a42990200000f73c6c61186348532a4000017e334ad18634853280080017e334ad1863485522008001afba16acb1a40990200000f75e735658d204c81000006f6bd0b5658d204c88000407b9f39ab2c69026408000035ecccd5963481320400001f535e85ab2c690264c8000030b8568e85a50190000000c2d05a36169406400000006af50d1b0b4a03220000017ed584642d214680000000f5d0f236169403400002007b43c8d85a500d00000001eba1e46c2d280681000005f9d21170b4851a00000017eae908b85a42a910000001ad60d45c2d280680002000d5d60d45c2d2806810020061682d1b0b4a03200000018505d68c2d281480000000d4ea1a3616940644000002fce908b85a428d00000001ab60d45c2d280680000400d4175a30b4a01a00000003520bad185a500d02000001ad05d68c2d280680002005faba422e1690aa440000006a6b06a2e16940340801002fc7eae1d0b485320400001ee6ee31385a42a90200000f777a970e85a42991000080bb9c6b88c2d214c81000007b8d39c461690a640800002ef59c6b88c2d215499000000d4835aa6169403400100007a4179530b4a01a00080003526865d50baa01a2008001bdb486a985a500d0020000de9b486a985a500d0220000c2ba195742d280c8100000615b14aae169406408000006a41ad530b4a01a04000003d60bca985a500d02000001e9a1e54c2d280681000000f55343ca985a500d3200000deba4354c2d280688000000d4b14aae169403440000005cf1a4354c2d280c8d000006f71b999542ea19488020007d597a995c2d218c81100005fac2e640b8851600000017eb0b9902e214580000005f8d85cc81710a2c0010002fd6671105a428b0000000bf1b338882d214581000005fa531c441690a2c0010002fc698e220b4851604000017e7298e220b485162008001467ab11185a428b0000080bf58f4441690a2c00000028d3562230b4851600080014674b11185a428b0000080d4474b11185a429a00040801f695c441690a1c0000002fc74ae220b485460400001c68cd11185a428b0004000a31a5888c2d214581000007b8ca638882d214d01020005f9d99c441690a2c0000202fcde95c441690a8c4000202fd2cce220b4851600080017e36671105a428b0200000bf39a571105a42a31004000e346cd11185a428b0004400bf174c71105a428b0200400bf68e98e220b485170008801f5b0bd502ea11180000007d652f2a0b484160000001f53617aa05d42230004000deb22656969402c00000035e65cea20b4845204000017eac8951a5a500b0004000de986ba882d210581000006bdd86ba882d211188020006f5d8f344169088c00002006b63cd105a42070000000d7db1e6882d211180020000d5c2eb44169081c00002006a9c2eb44169081c02002038acc1aac5d42070000000de9b1e6882d2111810000071ab30546969081c00100006a6175a20b4840e04000002eb6175a20b4840e8008001466e6151a5a420b0000080bf57a3ad105a42231000080d7d72ea882d210580020005f8d99aa4169082c0800002fd6e8eb44169088c40100038d5b30546969081c00110006b5c2eb44169081c40002037b5385d6882d2121884004051b561430b48516000000146a5850c2d2145800000051a52c2861690a2c0010003eb0bae215c408b0000000fac85d710ae20458002000518eac2861690a2c08000028c6961430b485160400001a832961430b485340408001bd85d710ae204580000005fa42eb88571022c0010002fc758d420b4851604000017730d6a105a42990200000d7b94c6a105a42c91004000de9ba39482d218581000006f4d31ca41690c2c0800003ea6531ca41690c6808100037a74ae520b486160400001af34c72905a43190200000d7994c72905a431a0204000de9d2b9482d21858100000614d2c4a61690c2c080000350652c4a61690c6808100037ae98e520b486160400001a872962530b486540408001853a3129a5a430b0200000c2ae7462534b486168c00001a832962530b486340408001bd54d31ca41690c2c98000030b9a94b12985a430be004000a3ba639482d21868100000616ca5894c2d2185880200051cd99ca41690c3408000037a99d2b9482d2185a9000007c0c66894c2d218d01020006f5334c72905a430b3200000d7ad652c4a61690d24d010002fc66ad420b4854604000017e30d6a105a42930200000bf1b0d6a105a42930280000f71d635082d215481000005dcc35a841690a640800002fc6531a841690a2c0a000028c7561430b485460400001c634b0a185a42870200000e3194b0a185a428702800001ab85d710ae204381000000d5485d710ae2043a002000718eac2861690a1c08000028d59d5850c2d21518d000005c0ca5850c2d21470102000719534b0a185a42873200000c3aae52c2861690a8ce010002fce175c42b881160400001bdb2175c42b881462008001462ee0a185a428b0200000f77c758d420b485521c00001b8319a1430b4851c0408001c678c35a841690a345800003ebf194c6a105a42e80e04000fae95aa4169082c00000037b0d6a905a42130000000d7d86b5482d210980020006f61ad520b484160000001bd94c6a511a408b0004000de9d2b5482d210581000007d4c35aa4169086408000035eed31aa4169084c40100030af461534b4840e000010035b1e5482d210380000000bad8f2a4169081c00100030ae161534b484260000101c6b2161534b4840e00090003585d6882d210380000000d652e3a8475021c00100006a6c79520b4840e04000017e30bad105a421302000001a990bad105a42070240000bf385d6882d2105800004051abc5d6a08d204700020400d6bd1d6882d210388000405f8d99aa4169082c08000005d6e8eb44169081c4010002fc642eb44169084c08010037a6485d6882d212181202005f8dd1c441690a2c0800002fc698e220b4852604000017e3298e220b4851604800017eaecce220b4852620001017e36671105a428b0200000bf596671105a42931004000bf174c71105a42930200400bf18e98e220b4851604808017e76170a05c428b0200000bf3b0b8502e214981000005f91b0b8502e214590020005f9d31c441690a2c0800002fce531c441690a2c4010002fc6cce220b4851604000017eacd99c441690a2cc800002fc6531c441690a2c0900003dcf1a638882d214c8b000006bebd298e220b485326808001f5b0e4582d210580000007bab86a2c169082c0010003eb29c8b05a420b0000000f7570d4582d210580020006f6999a233484160000001f52e5c8b05a420b0200000fa97664582d210581000006f61baa60b4841600000017eaccaa311a408b0004000bf1b0e4582d210581000007bad70d4582d210588020005f8ca722c169082c08000035f6b86a2c169090c4010002fcdd86260b4851604000017e6ec31305a428b0200000bf3b318982d214581000005f997298982d215181100005f9dd0c4c1690a2c0800002fccbb0c4c1690a2c0880002fcec3a160b485160400001a871d22170b4855404080014677110b85a428b0200000d438e910b85a429a0204000bf17668582d21458100000718bd442e1690a2c08000038cb17a885c2d2145a300000718bd442e1690a2c08000038d517a885c2d2145b100000519d3844e1690a2c08000028c63a442e1690a2c08800028c63a442e1690a2c0880002fdf1b318982d21458b0000051bad1d22170b48517a0080014631d22170b4851604400014658dc442e1690a2cc8000035ebe8e910b85a42c93404000deb729a982d211181000006f5bb0d4c169088c0800002fcecc7260b484160400001bd65ca6a60b484460440001bd73535305a420b0200000deb2ec35305a422302200001abb0e4582d210381000000bad70d4582d2103a0020000d5ca722c169081c08000005d6b86a2c169081d0010003eae98f2a0b484460400001852e1153a5a42070200000c2dc5c22a74b484463400000352f4a8b05a42070200000dedc5e95160b484463400001bd70dd5305a420b0200000bf32ccaa311a40a30220000175ae1a8b05a42071004000defa6c39160b484163400001affad70d4582d21148e020000bad70d4582d210388020006f6e331a8b05a420b1a00000faea6b86a2c16909a03810003eadca5560b484160400001bd6e52ab05a42130200000deb7295582d210581000007d597295582d210581100006f597295582d210981100000d5b86a2c169081c08000030acb86a2c169083808100006a8b86a2c169081c80100006ae98d6a0b4840e0400000352e1a8b05a420702000001aaa5c35160b4840e64000017e2e1a8b05a42130200000dedc5c35160b484263400000356599546234810e04400017e2e1a8b05a420b0200000dedc5c35160b48416340000035a5c35160b4840e20080017e5f170d4582d21059c020005fa970d4582d210988020007d7565c35160b484b01c080017e31ca6260b4853404080017e35ca6260b4854604800017e35d86260b4854604400017e31ca6260b485260440001774747298982d214caa0200061cd7618982d214a81100006bf9d1d86260b485326808001f5d0d6a08d204580000007d6686b50469022c0010002fda965411a428b0000000f75d0d6a08d204581000006f6979a8234811600000017e98bad411a408b0004000bf531d6a08d204581000007d4c31d6a08d204588020007d753da823481160000001f59a9ed411a408b0004000fabb0e6a08d204580000407d63b0e6a08d204d0002040615ea4352569022c0000203eaf52ea823481160400001f5aec39a823481340400101f5a5e6a08d204580000007d652f350469022c0010003dd4c75a823481160400001f5b0c75a8234813404080017e74bcd411a408b0000080fa974bcd411a408b0020080bf5a5e6a08d204581000007ba9a5e6a08d204581100007d4b31d6a08d204588000407d71663ad411a408b8020080f75d4baa08d205181000007d4bd0baa08d2045a0000407ba995d50469022c0800003eaa195d50469022d0010002fd4dcea823481160400001bd30dcea823481462008001f52ccaea823481162000101f550995d50469022d0011003eaccaea823481160400001f550caea823481168008001f572979415a40a30200000fabb0bca08d204581000007d4d7a175411a40a33200000bf3a73ca08d204581000007d5cc6baa08d205188020007d5c32baa08d204588020006f6966575411a408b3200000fae36195d5046902a4d0100005d6979a8234810e04000002ea6979a8234810e050000185acc75a8234811c040010185b598eb5046902380a002006a5ea5d50469021d00002005d5d3aa8234810e0400001f5b9ea5d50469028c6800002e15b84552c6902380800202fc5e7a1ad411a40a338000801aba5e6a08d204381000000d59a5e6a08d20438140000615c31d6a08d204701020000d69663ad411a40873200000bf53a18eb50469028ce0100006b5d2f350469021c40002006b4bc5d6a08d2043884004071a9670aa58d204381100006f4d74bcd411a408b1a00000f71d662eb5046902a470100030ae131d6a08d204701022005fa9ccc75a823481167000101affa9663ad411a40e11c20080bf1b0b4608d214581000005f8995a304650a8c0800002fd8995a304650a680810002ee4cad18232855204000017e44cad18232852620080017e26568c11942a30200000bf326568c119429a0204000bf1d4b4608d214581000005f8d85a304690a2c0800002fcd1b0b4608d2145b1000007a19d584618d21550102000518d8c230c690a2c08000028cf1b184618d2145a3000006a19b184618d214d010200051b146c61186348517c0080017e44dcd18232851620080018766568c119428d0200000bf344cad1823285522c000017e44cad1823285262008001eee9932b4608ca16c0b020000b8911d4618d2a0581400006f5939d4608ca185a002000615921d4668caa0d01020006bda2447518634a846e0080017765e351823486522008001ee25c1518634a8160440000374697054618d2a149a020000f8cd4b4608d2143a002000518cb0b4608d2147010200061d332c2d18234854a68080017066c6118634851c040800187e59b184618d2151ac02000719a26c6118634850ee008001c6c55c6c61186348547c0680003e44cad18232850e20080017779132b4608ca1548e0200061eb50cad18232851a68080017eab644cad1823285527218001eeba96b411a408b0200000fa97616ac11a408b2000080f75b0b5608d204581000007d4cb0b5608d204590020007d4bc6b5608d204588000407d4cc6b5608d204588020007d4d7616ac11a408b2020080fabb0b5608d204581000007d54b0b5608d204590020007d5ca5ad0569022c08000037aec2d5823481260400001bd35d85ab0469024cc800003eae635ab0469022c4010002fce9cd5823481160400001bd45e35ab0469022cc8000037ae195ab0469024c40100035e5d9616ac11a40993404000c2e7a975411a408e020008017574eaa08d204381000000d4d7a975411a40873200000b8398b0acb1a408e02040001aba5e5608d20438100000615178b0acb1a40873200000c2b8f1ad58234811c2008101c6a59c159634810e0400801bd473c6b5608d20459c0004071a96705658d204381100006f51d31ad58234811670080003565995ab0469021c4100203eaf5aec2d5823481a23840101bd94b4682d210580000006bed85a34169082c00100037b8cad105a420b0000000de9d634682d210581000005fa175a20b484160000001bd34c6a511a408b0020000deb94b4682d210588000006f4cb0b4682d210581100006f6c2d1a0b4841600000017eae1a8b05a420b0004000deb86e6882d210580000400d6370d4582d210380100405f9d33344169082c00002030a7421ab4b484160400000352f58d1a0b4840e2000101bd85d6882d210580000006f652e354469022c0010002fc6175a20b4841604000002e35e95160b4840e2008001bd90bad105a420b0000400bf52ccaa311a408b0004400debb0b4682d210588000005f8c70d4582d210581100006f6b85d6882d210588000406bed8e1a8b05a42431004400bf1d2b8502e215481000005dd3d2b8502e214c82000405f8dd1c381690a2c0800002eea695c281710a641010002fdac2e140b8851620000018736c2e140b8851a04400017e2ec2e140b8851604008017ed5d85c281710a4c4080202fcec2e140b885160400001ee72c2e140b8853404080017e74c71105a428b0200000bf1ba38702d214581000005f9337470e05a428b3200000bf3a638882d2145880000061dda638882d214681100005dcdb0b8502e214c81100007b9a36170a05c42991600000bf346d85c281710a645880002fcec2e140b88516040000146cec2e140b8851c040010170d1ba442e1690a3808802028ce962230b4851604000003e31d9a160b4850e2008001c631ea2170b4850e20080017eccd8f4281710a2c68000030f4a8f510b85a428b3804000c39b6170a05c428d0220000a3346c2e140b8851a2c00001c6b1ba442e1690a1c4080202fdf176170a05c428b1a00400d7f5a474885c2d21648e022005f9bb0a8c1690a2c0800002fce5654c0b4851604000017771ea5460b4853204100017eaec2a305a42a91000000bbd2ec2a305a42a91004000a31a5850c2d214581000000f8c86b5082d214381100005f9b32a8c569022c0800002fc5d85460b4851604000017e78d31a841690a2c68000030ace2c296569021c08800028c6961430b48516040000146ccd2c2861690a2c68000038c652c2861690a1c08800028cb334b0a185a428b3804000ded8ccaa315a408b1004000e3666850c2d214588000005f9e34c6a105a428b1a00000bf12ec2a305a428b1004000e36e6d31a841690a3618800037a6d8cca81710c2c08800037a65ccca81710c2c40100037a6d8cca81710c2c08800035eca96332a05c43195404000d79d7332a05c43290220000de98e532a05c430b1004000deae6d8cca81710c2cc8800037063344a61690c3808100030b9a2cd12985a430b38040001e936332a05c43071004000a3e28d8cca81710c34d0100030b9a88d2c4a61690c2f80d00038ba3344a61690c2c40100037b5936332a05c430b1a20000d7fca534b12985a4349382c000
private def guide4_7 : Nat := 0x400000000000000000000000000000000000000000000000000000000022888a2000000000000000000000000000000000000000000000000000000000000000000000000008a2888a28800000000000000000000000000000000000000000000000000000000000000000000008a2228800000000000000000098000000000000000000000000980000000000000000000000026079e00000a00007879e780000000000000069a1a68000000000000000000001a0006869a68000000000000000000000001a1a68165859658596585965801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888a28804000000000000000000000000000000000000000000000000000000004000000000000000000000400000008862880400000000000000000000000000000000000000000000000000000000000000400000000000000000000004000000010004040101000100000000000000000002aa80028002800000005e79e0100000000000000000000000000000000000000000001a00280001a680680001a69a04000000000000000000000040000000168004684011a10005a681596585659615965800
private def word4_8 : Nat := 0xfad760299ad211880000040d5d81ca8a71106400000230a2b95a2a5441900000001aba2568a8d106400000030a2c76229d44190000000fab941acd6908a400000030b058ec453a88320008001f5b183514ea11480000000ba4a1d88a7110640010003dd738d129c429900000001aea2344a7540640000003eaec1112a541990000000fabb0544a75086400000030b630d129d420b0000000fad8c344a7508a40000003ea6561a253a8432000800146a23ad431a44190004000deb774a8952a0cc80000040d5ea2344a7540a400000230b73829655c84260000011f5b9c14b2ae42310000008e359587094e2145800000461688eb50c6910640000023dceb821654c85320400001f579c14b2b542190200000f739587094e214c810000061588eb50c69106408000030ac59592ab50190000000c2b16564aad40640000003dd5c0f12a342990000000fad703c4aad086400000030b630e929d420b0000000fad8c3a4a7508a400000006b250d4a6b48832000800037ba86a531a44190004000bf5b9c6894e214c80000040d5ea2344a7540640000023eaecd4b29d42190000000c2b162acc69106400000038af414b2ae420b0000000fa9760a594ea10c800004071989516634a83200000018581e7614ea20c800000061631358ca7510640000203eadd80a66b484320400001856c4d2b29d44190200000e360e565151aa0c8000004616d0e3a8a7110640000023eb698cd4132845200000057e86570a09942990000002f7385c0e1c8b42990200002bf33638504ca145800000461dc2e870c45a16181000047d7172b414a811600000017eb198d046214580000005f8d8cc682310a2c08000037acd95a0a3408b0000000bf3b0c6822d0a2c0000002fc5d86341168516040000185660ad551a0458000000519d8233916851600000014666c119c8b428b0200000facc5cad052a045800200051ac62339188516000000146663119c8c428b0200000a31b188ce46214580020006a193188ce46214d01020006f633656828d022c00100028d6611968c428b0000000c3b3288cb462145810000061cbd446622d0a2c00100030ec9d446622d0a2e0010003eb6b85d411684320000005f56e532a08c418b0000010fa995c2ea08b420b0200010fab8e9b104620c580000046f5b94ca8231064c00000206ae560b8a2ad104c0800022fd4b8d105a428b00000001a82e346969402c00000037a688d1c9d500b0000000bf1a5c6882d214581000000d482e346969402c0800003eb0bad109d420b0000000fad8f344169082c0000003dd6175a20b484160008001eeb0bad105a420b0004000fa9d2b44275082c00000030a6e81a253a84160400001f534ccd105a420b0200000e3194351a390a2c00000037a6175a213a841604000017e363cd105a420b0200000bf531d6a08d204580020007bad85d6882d210588020006bed85d6882d212188020007d6d8cab04290664000000beae566a811a83160000041f5ce835388d500b0000008fa991e35308d420b02000081ab9a83136a544230200008c2c70d2a046a0c680000010d6b86c4c2b1021c00000830a5c6694c235083400100086b1e66c4c295021c00100830adc3626158811a0000005852e334a611a841a04000043575c3626158810e0400040356ccb110a5418700000081a990bad109d42070200008bf3b8bad411a40a302000081acc63ad409d40870004008e2e2e334a611a841a2008005bdc5c6694c235090c4010083eba52166e9484320000005f57998b316240990000002deb8ce35846a10580000017d7464196a3106a4000000beaf4c458dab10264080000beaf4c458dab10264080000beb2175a20b484160000011f5b4bcd411a408b0000008e33b2906368c428b0200008c3bb2906368c42c30200008bf3ce97a045a14981000005f9cd4b501690a4c0800002fcec65a821485160400000356232d4b1a440b0200000fa985d6882d210581000007d4c2eb44169082c08000030ae981a38b484160400001f574ccd105a420b0200000e2b3a074d4f2105810000061563740e929d420b2600000faaa6999a20b48416c4000017e70bad105a420b0200000bf385d6882d210581000005f998eb50469022c08000037ba985d6882d210599000007d7d30bad105a42491600000fab75c3ab08d42190200002fab79c35306a420b0200020fab91d39314a420b02000081abd4432b6a544230200008c29719c6b08d420d0200002c29ae1a5410a418d0200002fae2f4c458dab1023588000086ae42eb44169081c0800022fcee2eb50469028c08000238ce9ac3322650a1c08000238cd1b2906368c42873200008f72c6ca418da310b843800022fd6329c10a428b0000000bf58ca704290a2c0000003eace89d162408b0000000dee2e274589022c0000002ee5ca538214853204000017e36329c10a428b02000001f39717022d0a1c0000002fce5c5c08b42a30000000e317a82e445a1458002000718bd417222d0a2c0010003eaccc9d162408b0000000c2e30275d89022c00000028cdd20b911685160400001466e905c88b428b0200000fac6744e8b1204580020006f662e274589022c00100028cdd20b911685160400001466e905c88b428b0200000a322e905c88b428b1004000c3a2e905c88b42c31004000fabb195608520c580000087d5d8cab0429062c0000042fd6b854621485260000011f575c2a510a418b0000008bf1b632d4099429302000081f57a82d489d44130200008c2c70eaa046a0c680000017d73842369690834000000b0ae334a611a841a000000585919a5408d418d000000217590bad105a42070004008175b8bad411a408700040081a990bad109d42070200008175b8bad411a408702000081aa32334a611a840e2008021bd4646694c235090c40100407ac188bd5a500b00000001e8661af235402c00000006ae830d6d1aa0160400001bdac435e46a80580000000d5d061ada35402c0800003eb718ab11a408b0000000c2c70855d8d204580000407d6338d611a84160000001f5719c6b08d420b0000080c2bb0835b46a10581000007c2bb0835b46a10d01000407d6b98d611a841600000018577406b68d420b0200000dec671ac235082c00000037ae338d611a841600001018576106b68d420b0200000c2a76106b68d42431000080bf37298982d214981000005f9b80caea71102c08000030adc225753881160400001856cc06ba99420b0200000c2966035d4ca1058100000616a2cc06ba99420b6200000a3166035d4ca10581000007d562cc06ba994249160000017460d51c2d2a0580000047d5d66154429062c00000207d6c0598aa31302c08000237b2971aa234811600000103eb602cc55189816040001035719a6208c41870000008175719a6208c41870200008c2d8e334c4118831c04001103574c6a905a42070000008175b2bc6208c41870200008deb86b5482d210580000045fab8cd3104620c581000046f6c719a6208c41c31000088bf38e531305a42930200008bbbaec31305a42a902000081f5719a54162418702000081f366570a099428702000081f2c6d70b8822d0a1cc8000207ce9b1c282650a1c40000238db9b5c2e208b428d8600008
private def guide4_8 : Nat := 0x800004200000000000043cf0f3cf013cf008000000000009800000000002600000000009a60001e1e7879e0042000000000008000043cf3c3cf013cf002108000161604216596165810b2cb0b2c2cb2c04b2c004000100002100000000000000000000080000001e1e79e0279e01000000000000000000000000000000000000000000000000000000000000000155405405400000000000000000000000004d34c0000000050050000000f3cf0f3cf0021000000000000000000001000001000040000879e7879e7878279e0042100000001434000003400010000013400040000842cb2c2cb2c085965859658596596160965800
private def word4_9 : Nat := 0x7ba3a1945468562000000035ac475151a20c80000000d6b1a2a54688320000001850e66a9b1a21880000000d7311aa6c68832000000035cc46a9b1a20c80000000f73115c6c688320000001852e074d45a11180000006f6b99d211684260000001f565c0e9a8b42310200000fad733a422d086400000037acb81d351684920400001ee35c2e208b42b10200000f7570b8822d0aa40000003dd5c2e208b42990000000f71ae171045a14c81000007d59d6220c686620000001c662588951aa0c8000000718b12c44a8d506408000007c731622546a83204000017ec6b88851a1518000000518bd4444a8d0a4c0010003dd31ae220c6856200080017ea6388831a14980000005f8d31c4418d0a4c0800003dc698e220c6856204000017e76688831a14580000005f8bb344418d0a2c0800003dc758e220c685520400001ee94c71106342990004000fa994c71106342d80204000f7694c71106342998004000deb875504ad024c0000003eb99ad412b40b10000000bf6a595042d0a8c0000002fcec2ca821685260400001ee76165410b42b10200000bf6a595042d0a2c0000003dda965410b42a90000000f73b0b2a085a14c81000006bdd8595042d0b240800003dc698e220c685620400001ee34c71106342990200000f71a6388831a14c81000005f8d31c4418d0a4c0800002fcb1a6388831a1498d000005f9d31c4418d0a2c0800003dce98e220c685520400001ee34c71106342990200000f764698e220c685330c00001ee4cd31c4418d0b258800003eb5e2a510b43310000000fad70a9442d0ca40000003ea5d854a21686320400001f535c2a510b43190200000e2ea5a9442d0c9400000030b5906588b43230000000c2974832c45a18580020007d4d6419622d0ca400100037ae52cca11686160400001f572966508b43290200000fab2e906588b43190204000fae35906588b43198004000
private def guide4_9 : Nat := 0x80000421e7810f3c3cf3c04f3c0200989a60000026260007879e079e1e7879e004210b2c2c0842cb2c2cb0216596165859658096580080002000042000001e043cf0f3cf013cf0080000000000000009a6000000000000002aa82a02a0000009a60000000a02800000079e781e7879e7879e78010842cb0b2c0842cb2c2cb2c085965859658596596160965800
private def word4_10 : Nat := 0x7159745d2359021c00000237b4d62e91ac81a20000011bda6b14c8d143510000008
private def guide4_10 : Nat := 0x4514070000a50e7090b2c0842cb0210b2c08421658108596585965810659658586596021965800
private def word4_11 : Nat := 0x616541986c6c216000000185950661b1b091800000061cc68330d8e848c08000030f654198cca42260400001f532a0cc36361310200000c2d4c330c76042c00000030a55619863b0226040000187b6a619863b02464008001c688866332d0858000000614a74330d8e042c0800002ee53a1986c70232040000187ba54198cca42260440001f532541986c6c2622008001859540cd32b610b0000080facaa066b949094800004061cb8d0661b1d091880004061e995066332908981002007c2db10663949099010020061dc4c334d72842c00002030f6aac332564844c08010030f65558664ac90898140200714c543399b0842c00010030a7a74330d8e042c0801003eaa294331ca4846440002038a7499066b36108988100407d6cd620cc72921311004400bf1d533318ec09481000006bcca9980d10346408000006a654cc06881a700400000353546653280d290200000c299546653280d311004000de98ab301a2068588000000d4c55980d1034a440000038a76a9994d72042c0880003ea6ca9980d10346408800007c6ca9980d1034e008800028c5c40b865742160400001af36205c32b61290200000a3396205c32b610b4004000a31aea05c363810b2004000d7992a05c36361292004000a35a502e474b08581000006bed281723a584a408000028c5c40b865742160400001f5b8d88170cad84a458000035e5c40b865742320400001f5b8ba8170d8e04645800003eab19502e1b1b08ca30000051944582e474d091880200061ca8c170bd6842c0800003eab3a982e47490948b0000061ca4582e474d08981100007d5672a60b91d242702c080018529aa0b86c702160440001f52a2a0b86c6c2520440001852d505c363810b1000000fa9cdaa0b86c702322c000018746c54170d8d842d48000030a5294170cad842c0880003ebf1b6205c32b61291620000fa94b505c36361190220000fafc6ba8170d8e04645880003eb91b2a05c3636119c2200001a99546453280d311000080fa9f156443600d190200400faaf546453280d194000400fae9d4acd06881a328008800352a4559808b0346480802035e96953221b0068ca0202005fa9855223108689880004061eca543431086988100200615cb5305c8e921230240400c39ca305d2eca1130200400fafd5d4c1723a484e03800203eb936a82e195c08c82100407d4ab150632ec61190221000fa9ed505c32b81190200400d4635b54170cae0438c8002030a999150632ec610b7000080de9cd3a0cd29642322010101ee2f479a06594b21311c20080fa9593a0c65d902320441001a83aa6d505c32b81163220080faa3abad03197640a8b810040615caa18c312829888020000d5aaa18c312828c81100005c1a0a981bb0428ca0100007d7c52981bd4028c8802000615176c4606c580a328c40001af6958606ec00a324040001bd59db1181b16028999100000d556958606ec00a6264400002eb5a96304460a26200800185b2b51d04460a6220080017eb5475886300a2620080018535ca9c7410e029c07020007d4952866195b08c88020000d7275aa2564390a1c640800035ad48a876111b285b8020006f72713b1d06060a1c64080002e59c36b51d04460a32a4700017059d4c562111c28999100000d777156a89590e428719320006a13b5488562111b2a1b8320007d5e8a534372805190280400d7b5958606ec00a32048080035c9c92a21d744050b7004800d7a756b110e3828298a920200614d41992b2c2160000001f5713acc159210b0000080a35558664ac908581000006bcc46b3018d842c00002035e5335980c70216040000146c5321994c7021608001017eb0c5598232c2160808001f5b0c5598232c2b00808001af35c6ab3018c85444020202ee622cc14181a160400001ee311660a0c0d2a0200000bbdaa966510b81290404000176911660a0c0d190404000c2e911660a0c0d380404000d7daa33288c908581000005decaa33288c908c82020000b9628c660b010d311008080deaaa33288c908588000006f74d5332885908581100006f4aaa33288c908590100000d74b11660a0c0d190404400f76b414cc16031a700808801afb13a5c0e1210b0200000a3696205c729210b0404000d79b0aa5c0e161190208000a35c5a20b961702164010101f5d4c28172b8585c01080202fd6b4697042e042c10100035f6b4697042e04a410100035e5a34b821702160400001f554b4697042e042c5800003eaa968d2e085c085a3000005f8d50d2e085b08581040007d5631434b8216c2542c08001af35434b8216c2320410001f558d68d2e085c08d0b020007d7331434b8216c23584080017e71474b81d242160400201f555c4e970384842c5800002fd5145d2e070c08982100407d5672274b81c242342c08001f5ddd913a5c0e121388608080c29ad105cb0b810b0200400bf2ae274b81c242162c00001bdb4a8697042d842c40202030bf3b6205c729210b1620000f76b5160b95c302b00808801f5c5a89d2e0709085d1100006a3770b88172c2c846a1811002ee6d50b94465846408200030b7550b804ad94e008200030ad1a997040e829881100806bde5196258c028c81040007ba971465896300a348c08001bd70c54bb0565842c4012003dd750a170581b29c010420051aa529630ae328d01100007d5536c45d8216c2164c40001c54ccd11628ae32949a020006f5a89d2c49a8050b0220800e322e5ad162415828d23022007d6ca9c2e0b03050b2004400de9bbe8a976031b0898b202005c32aa068b82c0e142f8101002fd4d6553188cc08988020806bdd90aa5c0e161311008080d7da8ba5c0e181190404000fafce35298c46484683810003eb71a8ba5c0e1811a4604000bf234a759823302262008201f5f9cb13a5c0e121380e04100fafcca2eb8417204683810003eab588a2eb84172042c7310002ee6d4653188cb08c810420061ca72b561ac4648438c810403eb918e154b81c2c2358408801f554d4cd31866408593100006bd7c6c7152e085908c96160007d7766c8d531866109c43160007d7e72a72b8442c846838110030b8aba44e870ca59085f00e2007d7236a2e970386042e89010006a75d136ac3588c90839ab00400b8a6a32c4b1805310420080dea95aa4472b00a162101001bdb9169d3038e8050b70080801aac6b56181bb002989a100407c2e68caea21c94305380e4c400fad39a36160b902700808401a8b99a8bae105c811c4604100c2b54d4658c831b08731022000d7539585ab0b0e181070ee0400
private def guide4_11 : Nat := 0x15108484800000200008200800004212000000800020802000010840000000000000000000000000000000001091004000001110011000100000000024401000000080442010802020002440410104010000b002a4145071c110041004100410401040040c0000842a40000010000410040000104010001000000001040040001041001040040000085488800880008000000004022210022101008401004040005420822102084082102100054082088540821502085021400000
private def word4_12 : Nat := 0xded89830ca034a400000006b6260c3280d190000000c2d89830ca034c40000003eab574c32b81190000000fabcaba6195c09881000000d54ac186501a320000001afb6260c3280d2902000001aa95830ca0346400000005d6c4c186501a32040000185b6260c3280d380200000fad88170bd584640000003eba2a1c2e805290000000bf4d150e174029480000405c240a870b8194640000203512054385c0ca6200001003551d0e194028c80000005faa8e870ca014a408000006aa3a1c32805190000000bf3a986618ec08c810000051aa8e870ca014c408000006aa3a1c2e805190000000bf551d0e174029481000005c2a0e870b82146400002006aa44e870b80146500002006aa3a1c2e805190000000fa9b102e17ab08c81000006bea8e870ba014a408000005d1474385d00a3200001017e51474385d00a522000101a8a83a1c2e0851900000801aa913a1c2e005191000080fad902a1c2e065701000080fad88464bb184640000003eb621192ec61190000000ded88464bb1846400000037b621192ec61190000000f715188c976508c81000007b9462325d942320000001bd3531192ec81190200000faa94464bb184640000003dc6c42325d8c2320400001ee3621192ec61190200000faa94464bb184640000003dc6c42325d8c2320400001f55288c976308c80000006bcd88464bb184640800003ea6a62325d902b00400001f59621192ec61190004000decb108c976309480020006f6588464bb184a400100037b2542b25cac2320008001f59621192ec61310004000f745188c976508c80020007b8d5188c976508c81400006be28c464bb2846400100035e6d4c464bb204650010003eb14a2325d8c2320008001f536c42325d8c2320440001bd36c42325d8c2520440001f58a51192ec61190004000de9b621192ec61290220000fac5288c976308c80020006f4a8a8ac976308c81100007d55a988c976409c08020007d6b41c26570232000000170cd0b1982c28c80000007ba342c25d942320000001ee8d0b0976508c80000007ba262c25d942320000001ee29c0e132ba1190200000d79898b0976508c81000007d62a2c25d8c2320000001f58a8b0976308c80000007b8d68384cae04640800003dc6b41c2657023204000014669c163305a5190200000fa98a8b0976308c81000007d4c54584bb1846408000028c558c4260a1a520400001853546213280d310200000d79953b097a609481000007d4ea9d84c7604a40800003ea754ec263b02520400001ee3327612eca1190200000fa9a1310994469c01000007d4d68384cae046408000037a6b41c2657025204000014679aa2330505290200000de98a8b0976308c81000007d4c4c584bb284e008000035e6262c25d942520400001ee29c0e132ba1190200000bf645381c26574252c400001bd29d1612ec81190200000f71ce262c25d94232c400001f53151612ec61190200000fa98a8b0976309481000007d4a74384cae04640800003eaa9ad070995c08ca9000007d5535a0e132b81293200000c2b4e511982828c8100000616a69ca2330505293200000fa94e8b0976408c81000007d5a3151612ec61193200000fae3e2a2c25d8c2338400001f5cd585976408c80000007d7456165d8c2320000001f5d1585976308c80000007d5696165cac232000000177b94b0b2e561190200000faa72c2cb9704640000003ea9396165cb82322000001f55a585972b08c80000007d6e8ac2cbb184644000003ea9696165cac2322000001f5b1085976308c80000006a045630588ca320000001ee35a10b2ec81190000080d79b1085976308c80000406bcd8842cbb184640000202fc9c10b2e5a1190000000bbb4e085972d08c81000007c15823a5c0ca320000001773541192e5611902000001bdaa08e970328c81000007d5476305880a320000001eeaa3b182c405190200000f8151886976508d00000406f51a9886976408c88000407b9476305880a320000001f5b6210b2ec61191000000faa51d8c162028c88000007d4a7442cbb204640001003eb4d6842cbb204644000203ea54a2165d8c2320000801f5a6c42165d8c2322000101f5a6c42165d8c2322000101a8153b0181c28c80000007c284cca6511a320000001f015330182c68c80000000d6a8cca6501a32000000037b546653280d190200000ded59994cae04640000003eb546603050d190000000debd533318ec08c88000007175c9994cae042c4000003e1c54cc060b1a322000001f5ad032995c08c80000006a0355c06070a320000001a861aae030385190000080fa98a831976308c80000406bcd6818cbb204640000203eb150632ec61190000000fac5418cbb184640000002eed380c65eb42320400001f0b150632ec611a0200000bf58a831976309c01000007d4d4c194bb204640000203dd5395c06060a320400001bd46a60ca5d902322000101f53150632ec61190000400fa98a831976308c80002007d7d68194cae04644000003ea9395c06060a32200000177b5395c06060a320400801f5462a0c65d8c2322000101f5a6b40c65d90232200010037aac7602c5052902000001bdaa312974028c810000071ad51894ba014e008000006f558ec058a0a5204000018552a8c4a5d00a622000101f5b2a7602c4051910000001ad953b0162029488000000ded953b0162029481002000fad953b0162029c01002000fad953b0162029c01002005c1d09894c6214640800003dce84c4a6310a700400001af6ac760303051902000001aaeea8c4a6300a32a400001eecac76030305191000000f8742bb0195c28c88000000d6a75462531805193200000fad4ea8c4a6300a526400001eeb5a0632ec81190004000fac8a831976308c80020006bed6818cbb204640010003eb22a0c65d8c2320008001f59150632ec61190004000fab49d0632ec81190220000c3d5150632ec61130220000bbd5150632ec61310220000c3da98329764085800200061d5a9832976408988020007d545418cbb184640080003eaa2a0c65d8c232004000187b6b40c65d902162008001f5522a0c65d8c2322008001f0b6b40c65d902342008001bd2ac70d2e6c11902000001f5aa394162829c01000005f8e51c34b9a84640800002fc728e1a5cd42320400001773a270d2eca1291000000e29b9387172c08588000005dce89c34bb284a44000003dc6b42165d902320400001af36210b2ec61190200000d79b1085976308c81000007d4d5042cb9584640800003ea6a82165cac23204000017729c10b2e5a1190200000bf545382165cb4232a400001f52ac10b2e561190200000fab46a82165cac2326400001f568d5042cb958464c800003ea6a621a5d902320400001f02a310d2eca11a0200000fab46a621a5d902326400001f535410b2e561191000000fa9a9886976408c88000007d4a7442cbb204644000003dc8bad085976409499000007d4a9442cbb184644000003dc8db1085976308c99000006bd1b6210b2ec614932000001bd5547282c505310220000f7199470e2e5a1311004000c3d5546252e8053102200001f5b2a7602c405380220000fa9f7270d2ec811940200001f556382970029c01000007d6d89ca0b1014644000003eb6c4e505880a3220000003eb6c4e505880a700400801f532e4e525cb02324000801f546e4e1a5d902324000801a8613b182c485190200000fabca58c972b08c88000005c2852c0cb8194644000003dd9396065c00a322000001eea9a72c0cb801464c800002fc5696165cac2322000001af2ee8ac64bb18464c800002e09d1158c162328c99000007d5d52b20c642160000001bd754ac831909180000007d4a7033590221600000017e253819ac811230200000de956564331842c00000035f5ab2b20c642160400001a8ad0819a4331290200000dec55cac8329085800200061eaae56419484340800002fd53aa56418c842c0a0000350511033486e23204000017ea9d52b20c642160480001f555a103348662e02008001856e2159b0b210b0000080bf13158c866309180000406154a232cd842160000001eead4b19063210b0200000a356a08cd3190918100000615a944659b0842c0000202e15b5046698c84a808002030b14a232cd842160008001c6aa511966c210b0200000e35aa511966c210b0280000c2b5288cb36108580000407d536a58c831908588000406bed6a08cd3190b081002006162944659b0842c00100030f54a232cd842160400001eeb1c56320d642340408001afaac4232cd842920500001ee84c5632198c2340008101f5514763219842162000101bd5628ec64330850c42002035ea23046698d854440002037aab6a58c83190a188200407d5335980c702160000001f591aacc063210b0004000f754cd66031c08580020007d5335980c702160000001eea99acc063810b0004000dea66b3018e044c0000002fd2235980c6c2260008001af911acc06361510004000c2ca8331994842c00000030b2a0cc665210b0000000f758d566031908581000007bac6ab3018c842c0800003dd6355980c6421604000017eb1aacc06321130200000d7d8d56603190a881000007d6275980ba42160000001f5913acc05d210b0004000e355586642e908581000007c2c5586642e908d01020005faa8eb30174844c0800002fd744eb30174844c0c000037b11acc063610b0000000bf488d66031b08580020006be446b3018d85240010002fc5335980c702160400001f532355980c642162008001bd32355980c6428620080017e299acc063810b0200000de991aacc06321431004000fa94cd66031c0ac01000006bcc8d56603190a888020007baca9d3018c842c08000035f654e980c642460400001b8b6260c0752d230200000b8581306530168981000006a2c09832980b4c40800003dd56ae980c642160400001f5d16ae980c64216800800187aa574c06b21150200000ded91574c06321232004000bf154ba6031c08581000007d4c953a6031908588020006f4c953a6031909188020005f8a858331a0342c0800002fc52858331a0348c088000350502c194c11a320400000355222c194c01a262008001a85222c194c01ae02008001eeaa1b0b05c610b0200000fab8e2b0b05c211a0204000fab8a1b0b05c610b4004000f7550d8582e308581000007d5c50d8582e3085a0020005faa86c2c171844c0800003dd6b46c2c172042c80100035ea286c2c17185848010003eada96160ba421604000017eb9ab0b06c21230200000f757158582e108581000007d6a6e2b0b05c210b6200000dea2dc56160b842466400001eeae2b0b05c210b0200000dea2dc56160b8424664000017eae2b0b05c21130200000dea2dc56160b842266400001f5d5b8ac2c17084c61800002fd539a96252421604000018569a829763242160500001f07158216cca4234040800185a9ab042d994842d88000028cd18ac10b66521237004000b8585414bb19611a0204000e2d4d6829763242266400001f559c6a0a5d8c90b80b020005f8a66c2c1b2042c0800003dd6b46c2c172042c40100035f6b46c2c17205844010003ea5286c2c171842c08800037b5150d8582e308599000005faa31c56160b84216e008001f535c7158582e10b40b020007d4a50d8582e308581100006f6a2a1b0b05c610b3200000fa9ae38ac2c17085a058100035e5286c2c17185440880003eba950d8582e308cc3000007d4d71c56160b842b02c08001bd4cc64521888580000006f656a33418c842c0010003ea998c8a4311190000000bbca8c66831b08c80020006bea6632290c446400100037b728cd063210b0000000dc0aa321914c42c00000035f6b519a0c64216040000177b5a8cd06321190200000d450d464521988c81000006f6a719a0b842160000001bd9538cd05c210b0004000fad55c6682e108d01000005faaa9c6682e108981100006f6a719a0b842160000001bd5538cd05c210b0020000b8208c64521b88580100006e0a763201acc42c40000037a656a33418c842c4010003ea93319148622322000001f532b519a0c642322008001f5293319148622b00440001854c866531c08580000005fa46ab3018c842c00100028d5321994c702160008001466990cca63810b0000080c2a6990cca63810b0020080d7b4c866531c08c80000405f9488d66031b08980100406bd488866531b0a88010040615d5033718c842c00002030a4a819b632c21600001017eb1aacc063210b0200000a358d0665319085810000071ad8d066531908581002005f8b8d566031908988000406bed8d06653190a881002006162619b4b842160000001859130cda5c210b0004000c2ca986642e9085800200061eaac332174842c08000038d52ac332174842c0880003e15561990ba4234040000146aa2619b4b842260440001afaaa61990ba42a20440001857130cda5c210b0000080faa253acc119810b0020080bbd51d6602e908c81000005faa51d6602e908981100005f9351d6608c908988000406f526a3acc11921432020080ded88d66031b08580002006f6588d66031b08580022007d6588866531b0a4800220061526433298e042c40000035f6c6ab3018c842c0880003e16c6833298c852808800030a6a6433298e042c08010030f6e8d06653190a181102007b8d4c866531c0ac01002006bccb1aacc06321511004400c3db1386835908681000007c2d89c341ac84b008000030f6589c341ac849408010006a64a9830194b44c4000203506089c22910b4c44000202fc542c196601a1604000017e5142c196601a462008001f52a974c0e581190200000bf291174c0e5a1131004000f82b5170d0ec81341004000d7d56386831908581000005f8c56386831909188020005f915a3a4580868988000400d6a254748b010d232020080de952ba6035908588000006f4cb1386835908588020007d77b138682e1094811000071ae52ba6074908681002006f546a574c11921231004400bb9aa1708a440d1902004001aad264c1a0d85a1640401018552a85c2291035c04011002fd542e114881a160400001bd72c4e1a0d6424604400003eaa97088450d380200000bf392a74c063210b2004000c3d55160c8680d310220000debaa386831908581000000b8951d22c0434a408000007d4c4c196021a160400001f539d89c341ac84a45800003ead58e1a0c642320400001f535ca9d3018c84645800003eab3b1386835908ca3000006f5d51c3418c842c08000006a5151d22c04348c0880002fca151d22c04344c4010003ea995a3a4580868c8b000000d5330a8e916021a702c08001bd31574c063210b1000000deb51574c063210b0220000fab51574c06321290220000de98a574c06b210b1004000dea2d4ae980d642166400001f5f5a52ba608c90948b100007d4c52ba6035908c88020007d4e6a574c06b21191600000e32364c98341b0b468c810003eb93b2a74c0632119c220000bf34cd66031c085810000051ab4cd66031c08701000405f9450d8582e308590000400d6a6d1b0b05c81072020080d7a51436160b8c2c24040101857130cda5c210b0200000c298d410da6321071004000deb5538cd05c21230220000c2b49c0cda6321070220000c29cd3819b4c642163400001773f44e066d3190948e020006f5a55c6682e108981100007d7e6a30cda5c21190e00000bb97a35043698c84647010003ddab9538cd05c21388604000c2b4a30cda5c21070220000c29cd4619b4b84216340000035a894eb30466041c80802035eb56a3acc11921191c00080fafd5351d6608c90b807100405f8a4cd66031c08581100005195299acc063810d1600000176b5335980c7020e2008801bd58d4cd66031c0858d002006bcaaa1b0b05c61510220400faea6a86c2c17184661801003ddab95c56160b842b01c08801afb2a6650cc210b0200000fad95332866108d01000007d4d299943a6046408000035e622cca19942160400001bd3516650cc810b0200000f72aa96650cc810b1004000bf29116650cca1131004000bf2b516650cc81131004000c3daa332874908681000006f54aa332874908988020006bd445994332842c40000037aaa8cca1d242162000001bdde54cca19842160440001f5de54cca19842320440001f53294cca1d3023204400017eb11a630cc610b0200000bf588d31866308581000007b9d4cd31866408d01020005f9c88d31866308590020006bdc88d3186630a490020005fac6a98c330842c0800002fd6354c6198421604000017e69ca630e9210b0200000dea2e354c619842166400001af69ca630e921190200000fa9ae354c619842322c00001f5d5c6a98c33084661800003ea544698c331842c0880003ea544698c331842c08800030a6a20c719ac2160400001bd68c4698c331842cc8000037ad188d31866308599000007bad4cd31866408588020005fb555334c61990216e0080017eb5334c619902262008001af6ac88d31866308c9a020007d5532234c6198c2b02c080018532260cb59842162008001857530658e9210b0200000c2d2e260cb598421664000014631660cb59842262008001ee39c89832d6610ac0b020006f6c88d31866308588020007d6c88d3186630a488020006f5545994332042c4000003dca988d31866308c8b000005fb2311a630cc610b9200000bf1499a630cc810b0220000fa9aec6a98c33085245880003ea526698c33205600880003ebabb1aa630cc21198620000de996231d06b61230220000de9aea35c06381130220000fa9b2a35c06361310220000f714d431d063a10b0220000de955431d06361230220000fa94ac31d063610b0220000bba362b0c7418d84a4d0100037a52b0c7418d844c0880002ef8d8d431d063a1193404000f72a6550c7418d84e058100037a5550c7418d848c08800037a52b0c7418d844c0880003dca995431d06361381604000de9cd535c063810b1004000fa991535c06361291004000de98a535c06b610b1004000fab36294d7042d84694810003ea62d4d7018d84644010003ebe9aea35c06381191620000fae46ca8d7018d846708800006b496ac2c386041c4010002fd4b2ac6418e044c40100035ff52cab1906381191c04000faeacb2ac6418e04e218100006a5232c6418d841c0880002fd5689cb0b0e1210b3804000d7ad4a32c6418d84647010003eb4ad6352c6418c8465c070003eab5ca352c6418c846476100006a894ec64532041c40100035eb58a3acc11921191c04000faa7a999314c8e921191d84000ded88cb19063610b1004000dedc616ac2c386042c6880003eba9a8cb1906361198620000d7fd4a8d4b1906321491c64000bb988b32866508c81000007d4d459b033604640800002e0a851982c04b44c4000202fca231982c04344c4010003ebbc559b038484640801003ebbc559b038484640801003ea6c299b038684680880003ea6d299b038604640880002fca550b22584068988022006f77d1566c0e121190240400fa95694cd81c302320480801afb4a86b0e161190200000d410d421974588c81000005f9545c2c560888988020005ddd4e1743848464080000350b309c2c560988c8b000005fb4a9c2e870908c88020007d6ca8c35866308c88020007d554e174384846440000037a53a9c2e870908599000006e19a158432e8710b3200000d79499843ac811190220000fadc526610eb2044645880003ea52761ac330846441000037a8bb5a86b0cc21133220000faba55461ac3318544c880002fc544698c331844c0880002fc544698c331844c0880003dc5434e6198c2320400001f5d4c4698c33184643800003eba988d31866308c8700000519a28ba5c0e181160220080bf5a8ba5c0e181131004000d7ad6a2e970386046470100037ae68ab36070908988022006bdcb0aa5c0e161511004400d7948ba5c0e181190220000faea6c2a97038584643880003eba9b0aa5c0e161198620000bf6b5334c619902262008801f5d5c31aa630cc21580e04400f7155174b81c302b00480801bd35ed1566c0e121492640400
private def guide4_12 : Nat := 0xa48000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000034d000000000000000000000000000000000000000000d000d000d340d0000d0000000000000000000000000000000000000000000d000034000d02cb0440100000044010000000b0b2cb0020110010000030000044400110000100000000c00009080000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a681a000a000000069a01a00069a68069a01a0000040000000000000000000000000000000000000000000004000000000000000005a681a000469a11a10011a100469a11a1000048880088002000000022200220002000000000888860000880600801800000015965800
private def word4_13 : Nat := 0xdec543a599884640000003eb540e966521190000000bf4283a599684a40000003eb4a0e966581490000000fae52c2d99484a40000003ebaa94b66521290000000fadca3a599484640000003eb7298b66521190000000bf2c652d99684640000003dd0a16166ca1190000000fac545859b084640000003eab116366c81290000000fac545859b084640000003eb1516166c21190000000f74285859b285240000003ebaa95966521190000000faeaa56599484640000003ebaa95966521190000000bf2c652d99684640000003eb9536366c81190000000fae54d8d9b204640000003dd3236366ca1190000000fae54d8d9b204640000003eaac76105d21290000000fab563b082e909481000007d558ec20ba42320000001f56d4d6105d21190200000deb563b082e90a481000007d5162c34b902320000001bd713161a5c21490200000faab9d84170842c0000003ea8d76105c81490000000d7b650b0d2e40a481000007d53b1d20c642320000001f569d8e906321190200000dea763a418c84640000002fc6a319a0c6c2320400001bd69d8e906321190200000fad4e3a419484640000002fc8b8e9065a1310000000deba9c74832908c81000007d6a71d20ca42320000001f5a9c74832908c80000007d53b1d20c642320000001ee75a8e906321190200000faa763a418c846400000035eeb51d20c642320400001f575a8e906321580200000fae6a52c19484a40000003eaea95906321190000000fabaa5c4170846400000037b4a8e905c61290000000faaae56419484640000003eaea71d20b84232040000187aab95906521250200000bf26652c19684640000003dceb51d20c642520400001ee69994b065a1380200000faa363a417184640000003dd5d52b20c642320400001c56f282905d31190200000fa9a547482e30b401000007d6a61990ba42520000001f5716a602e909480000007d7455980ba42520000001f5962ccc05d21290004000bf4d156602e909480020007d654c33217484640010003eb2655980ba42320008001ee9a2acc05d21610004000fab8b53017484a40000003eaec59980ba425204000017e7a2acc05d21290200000faba853217484640000003eaee41990ba42320400001f5732acc05d21190200000f73d156602e90b081000007d5475980ba42520000001f57530cc85d21290200000bf389d6602e909481000007d628eb3017484640010003dce54c33217484e008100037aa44eb3017485250010003eaa3acc05d21290000000faba986642e909481000007d5c4eb3017484a40800003dce275980ba42d00400001f58a3acc05d21290004000fab962ccc05d21291004000d7b4a3acc05d21610220000fac51d6602e90a480020006f5aa986642e90a481100006f5489d6602e90a488020007d7541c30ba42520000001f58557082e308c80000007d6155c20b8c2320000001bd8557082e30a480000007d6155c20b8c25200000017ebaa0e185d21290200000fa98557082e308c81000007d4c2ab84171846408000037a6155c20b8c2920400001f545d7082e409480000007bac4eb84170846408000035f6275c20b842920400001f58557082e30a480000007d6155c20b8c2920000001f58557082e30a480000007b9ca9d8417085240800003dd5561c30ba42d00400001afb13ae105c21490200000d7d89d7082e10a481000006beca9d8417084a40800003dd654ec20b842320400001eeb2a76105c21190200000d7d953b082e109481000005fac55d84170846408000030f558ec20ba424a0400001eeb2a76105c21290200000d7d953b082e109481000007baca9d8417084640800003dd654ec20b842320400001f5b2a76105c21680200000f758557082e3094810000071aba8586174842c0800003ebab953b082e109487000007d4b2858697204640800003eb918557082e308ce1000007d5c4eb8417084a40800003ea5175c20b902320400001f5c9c4eb8417084670800003dd6155c20b8c2520400001eeb0aae105c61290200000fad8557082e30b401000007b9ab9d8417084a40800003ebab953b082e1094c9000007d7572a76105c21299200000d7945d7082e40a481000007d4a713ae105c21493200000fa94e275c20b842926400001f5ad474831908c80000006f6951d20b8c2320000001bda547482e308c80000005c0151834b0e2320000001f5a9c7482e108c80000006bed4e3a4170846408000035f6a71d20b842320400001f5a547482e308c80000007d6951d20b8c2320000001f545c60d2c088c80000007bad6a3a418c84640800003dd6b51d20c642320400001afb538e905c21190200000d7da9c7482e108c81000007d482a306961c5600800003eb2ace105c21190000000fac46b3017584640000003eba20e9a5c21190000000fac2ab8417184640000003eb0aae105c61190000000fac2ab8417184640000003eb2275c20b842320008001eea8bae105c81190004000f7589d7082e108c81000007bac4eb8417084640800003dd2155c20b8c2320008001ee90aae105c61190004000d7c8557082e30a480020007bac4eb8417084640800003dd6275c20b842320400001afb13ae105c21490200000fa992a2e505c61191004000d7d4a30e9a5c21490220000d7a913ae105c21511004000d7a913ae105c21511004000faca8b9417184a40000003eb2a2e505c61190000000faca8b9417184640000003eb2a2e505c61290000000fa99517282e309481000007d4ca8b9417184640800003ea6545ca0b8c2320400001f5a997282e409480000007d4d4cb94172046408000035f132e505ca10b0000000fad4cb9417204a40000003ea6545ca0b8c2522000001f532a2e505c61191000000fa99517282e30a488000006f6155c20b8c2160000001bd32a2e505c610b0200000f718557082e308c81000007d698557082e308c88000406f698557082e30a48800040616221cb4b8c2160000001f588872d2e309480000007d4aa739417184a40800003ea6221cb4b8c2320400001f53110e5a5c61490200000dec4eb84170842c0000003dd6275c20b842320400001bd52275c20b842922000101ee8557082e30a480000007d4ca8b9417185244000003eaa275c20b842922000001eeb6275c20b842b0040080187aac36305d610d0200000bbb6a1b182ed08c810000061eab0d8c175843408000030f5586c60bac21a0400001eecea36305c81191000000f76951b182e30a488000007b8ba8d8c172046408000035ee54ec20b842920400001852a916385d610b0200000fa9548b1c2eb08c81000007d722d1163a5c81199200000fad46222c74b8c2926400001ee28b161a5c81190200000fa94e262c34b842926400001ee6ae76105c21491000000fab46bb082e40a488000007bb16ea36305c81199200000
private def guide4_13 : Nat := 0x20000800010f3c04f3c02000002600000000260a00001e1e78010800068001616042cb2c2cb012cb0010000010001040100000800000000000001e0279e010000000000000000000000000000000000000000000000000000000000000000555155550155405405550150150000000000000000000000001540055000140000000003cf3c0084000000000000001434d03400000000d00034d0340000400000400010004d340d0000400041004000021659616596160965800
private def word4_14 : Nat := 0xf72859b033685840000003dd1166c0cda1610000000
private def guide4_14 : Nat := 0x15141c1c0000a1c2165810859604196596021965800
private def word4_15 : Nat := 0xd7342c65890a46000000185950709ae308980000007d6541c26b8c262000000185aa070995b0918000000614d50384cad848c80000030b150e135c610b0000000fac54384d7184a400000006a93a2c65890a46200000185b2a0e135c61131000000fad950709ae309888000005c286ab80c0e148c00010030a6540c66b8c2260000801f532a06335c61310000400c29aa032995b09180002006159aa032995b0919000200616454384ead842c0001003ea6a80ca656c252000080170d4355c06070a46200080185a6540c66b8c2262000801f546a80ca656c262200080185b620cc32b61230020000c2d950661b1b08980100007d6d88330cad84c400800030aaa80ca656c2460040001855aa80ca656c2462080001855150cc363610b0020000faaaa066995b09480100007d77d10669ae30948210000614d950661b1b08988100007d4db1066195b09888100006a0855c20d1234c44000002ee754e1a5e902522000001f537270d2ec81191000000fa9153841a2469c0800000518d8842cbb1842d0000002e15856304470a164000001af76210b2ec61292000000c29aa085972b0918800000614ab0434d8d844c4000003ea56560869b1b08caa000005c3b5ac6088e142c4000003ea6a82165cac2522000001852a510b35c610b1000000b83354a2166b8c234a400001f52a510b2ec61191000000faaad856304470a34640000146c8d8842cbb1842dc0000030b0d50174cad848c0101002ef4c54170d8d84640041003ea8d50174cad846402010030b91b103598eb0918820200616e32a06335c61131020800fadc6540b86c6c2622041001f0cc54e0a6b10a622000801a84e84e504390a3240008017e5d50e0a4470a704000801463aa82325cac22680008018579aa2564390a340400801ee3ea82325cac2700400801f5f14a232756c2322000201f5b89b1085976309c07002006bce5608c9b1b08c90002000d7279aa2564390a2c6400801856555608c9b1b089b8002007d4ed53329ae409888100005f8cb933318ec08c90100006f4acab361b1c08c9010000614caa02e995b09188200005df28a82e1b1b08c82100007d4aaa02e995b08c88400007d4d5282e195b08c8808000615a32c40d663ac20ee040001f529580ba6c6c2322080001bd3778a831976308c8e200007d4eba540b86c6c2704c40001f5b35418b0c0e14e00901003eaa6a8316181c29c202020061654198ec24216000000185950663b09091800000051b46833298c848c1000002fd6355980c642260800001afd1a0cca6321310400000fac4eb30564842c0000002fd547598232422608000017e554759823242464010001af88d66031b085800000051b46833298c842c10000035f946199632423208000017e36355980c642262010001f5594619963242e0201000185d540cd729210b0000100bbe2a066d8cb0948000080518e8d066531909188000805f8d8d566031908988000806bee3106658cb098880008061744c336970842c0000402fcaa8eb30464844c4000402fc9551d6608c909190100806bec46b3018d842c00010030bac6833298c842c1001002efaa8c332c6484641001002fc6d8d566031908988042007d76a620ccb1961701008400fae953328a5909482000007d74a999452c84641000003eba04cc14185a700800001f5b5466511921290400000c2ad546601292d311008000dc18ab300a6168588000007b9051982c04b4a84000003eb52b199442c84a80880003eb7ca999433084680880003eb9051982c04b4e010800028d9c40b961642160800001afce205cb0b21290400000bf5ae2a5c10b21230420000a35ce205cb0b210b2008000d7dce205cb0b21292008000bf36552e0b0c08582000006bed2b17038604a41000002fd5c54b821642160800001f539b8a97042c84a858000035f5c54b821642320800001a839b88172c2c8468580000350b37102e585908d23000005faa89d2e070909182100005fb28e9703a4842c1000003eab389d2e07090950b000005fad45d2e070c08988040007d5676274b81c242702c1000146ca260b95c242160840001afca260b95c242520840001852d505c94b210b1000000d42ce260b95c242342c0000146ab44c172b84842d50000037b6b8a97042c842c1080003ea73ae2a5c10b212a1620000f764b305cae121190420000b81ceb88172c2c84685880003519351305cae1211ac220000d7ab5466511921311000100dea91566c159210b1000800faa754665119211a4000400f418f44c8a2985a702008201bdbdc559b0384846809010037abb8ab36070908d20202005f9d8552e070b08988000806bdd8552e070b09888000805fadb13a5c0e121231040100ded8a3a5c0e921131000100fafcec4e97038484e038004037b546ac3588c908982102006bddb0aa5c0e161311008400fad8d586b11921190400400fafce3561ac46484683801003eab371566c0e1211a4600400bf6b5334c619902262010801eef9db1aa630cc21380e08400bbd55174b81c3023208808018729d8d586b11921163208400fae4558552e070b08d61202006beaaa18e831b09882100007d4aaa18e831b08d01100005dfc0a981c74329508200006f7a529958acb08588200007d5636c46560b8c2348c40001bdc94a6562b2c2262040001ee3eeb119582e308d13100007d4eaaa86561c2c26268400017ea5a96320c642160880001af36355980c6426220100017ea94759823242260840001f5f9d89d7082e109c07040005ded51d6608c908c88040006a0a79aa2330d6421c641000185a568a870b361085b8040007d7e75395c221642341c40001af5f655395c2216425258d00017e46d4f56603190859a200007a0e7166a88cc35908719340006f56aa98d56603190a19a700007d728a532b15961311020100d79d9586c6232c2344100801bd29c32a35c0cd61137008400d79751b118e8663098aa202006bf2aa3b190cc21310820100f76b5a96320c6427010108017039da9cae110b211c4608400c294ed51d8c866108731202005fb766e8d511986b21380e58400
private def guide4_15 : Nat := 0x1490210902100000000000021021080000000000010800000000000000000000000000000411004000000400004401000000010000110040000000404000b002210909000000400010401000008424000001000041004000021080000000000000000000000000000000002122008000002220022000200000000048802000000100884021004040004880820208020001082088408210208408400000
private def word4_16 : Nat := 0x1bdb1066195b09480000006f6c4198656c2320000001f5b1066195b09880000005c1074385c10a32000000170a83a1c2e085194000000faa94330cad846400000037b6c4198656c2522000001f552866195b08c80000006f6d88330cad84644000003eb6c4198656c2622000001bdd508c972c08c80000007d4d4c464bb204e00800003ea9562325cb02322000001f55588c972c08c80000006f554c464bb2046440000037aaa62325d902322000001f5ca515932b61190080000faab107498eb08c80200006f5294564cad84a40100003ea94a2b2656c2320080001f5294a2b2656c2328080001f54a515932b61190020000faaca515932b61191080000dea528ac995b08c80100007d5ab107498eb08c88200006f52528ac995b09488200006f7541c263ac2320000001f53540e132b61192000000f7550384cad84640000003ea93a2c25d902322000001bd5540e132b61191000000deaaa070995b08c88000007d4e55d84bb204a48000002e0950c4a5890a522000001f53726652ec81191000000faacabb0976409888000007d4a74584bb204650000003ea6e41c263ac23240000017e3aa0e131d61292000000fa9aa070995b08ca0000007d4ab0384c7584648000003eb8aaa070995b098b8000007d6d50384cad846440000037b6a81c2656c2522000001f569d1612ec81191000000fae293a2c25d90252e000001bd6ac0e131d61191000000d7e2aa81c2656c232e000001f568d50384cad84e0c800003dd5a10b2ec81190000000d7d6842cbb2046400000035f5a10b2ec81190000000faaac464b96046400000037aaa62325d902322000001f54e885976408c80000007d6d6842cbb204644000003ea9d10b2ec81190000000fadad085976408c88000007d6d6842cbb2046440000037b6c4198656c24a0040001bdb620cc32b61150020000f84154ac181b29880100006f52b052cc75845400800037aa550334cad849441000037a94a198656c21a0040001bdbac4198656c24a2040001f54a50cc32b61190020000dedd620cc32b61151020000fadd620cc32b61311020000f756818cbb204640000002ef7206331d61190000000faea818cc7584640000003eb5406532b61190000000deaaa032995b08c88000007d6a80ca656c2320000001f5aa032995b08c80000007d6d6818cbb204644000003eaaa80ca656c2322000001f555406532b61191000000faacabb0976409888000007c28a9d80b1214a44000003ea6e4cca5d902322000001f0a2a7602c4851910000001adcd5119624286a0000006f4dc8384c7584348000002ee7541c263ac2524000001bdb540e132b61251000000deb5607098eb08a88000007d553540e132b61381a00000dedaa070995b08688000007d6d50384cad84a44000003715314465890a1a2000001eea9a6288cb1214714800003ead581c263ac2322000001ee2ad50384cad8470c800002fd8aaa070995b086b8000007d6d88330cad846400800037b6c4198656c2320040001bdb620cc32b61190020000faaaa066995b08c80100007d4caa066995b08c88200007d5550334cad84640080003eaaa819a656c2320040001f536c4198656c2322040001bd36c4198656c2322040001bd36c4198656c2322040001bd39570e2ec81191000000de9d5387172c08c88000005f8dc9c38b9604644000003ea6e4e1a5d902322000001f535a10b2ec81380200000f76ad085976408c90000007bb56842cbb204648000003ea6a621a5d902322000001bd35310d2ec81191000000faa66a621a5d90232e000001f535310d2ec81191000000fa9a9886976408c88000007d4a7442cbb2046440000035e8bad085976409499000007d4a7442cbb2046440000035e8bad085976408c99000007d5175a10b2ec81383200000bf659570e2ec81292020000bb9f7278c2e581191020000fa9f7270d2ec81194020000deaaa02e995b08a80100007d5550174cad84640080003e082b1d0606ca320040001bdbac40b8656c22a2040001bdaac40b8656c2322080001bd52a80ba656c2322080001f5faa7312e581191000000fafb9394972c08c88000007d4dc9c34bb2046440000037b6a62325d9022a2000001afd531192ec81191000000fada988c976408c88000007d4a7442cbb204644000003dc8bad085976408e19000006f4a7442cbb2046440000035e8dad085976408c9c000006bd1b5a10b2ec81193800000c2b88566c2c842c00000037b62d190cc21230000000a32984659b2842c00000030ab282334c6c2168000001465308cb36508580000007d535746418e042c40000028cb282334c6c2462000001ee8a3b190cc211a0004000faa51d8c866108588000007d5551d8c8661085884000051923046698d844c4000003eb532ac6418e042c41000035e923046698d85844100003dd1435980d6c23400080017e88d66031b08980000005fa446b3018d84680010002fd2235980c6c234000800185d506642eb08580000007b8d8b3301ad84680800003eaa559980c6c2164000001f552accc063610b2000000f84ca866435b08d00020006152d43321ad842c8000003e1a6543321ad84688010002fd11acc063610b0000000faa88d66031b08580100007d5446b3018d842c0080003ea9435980d6c2162000001ee51435980d6c23420080017e511acc06361131000000bf2911acc063611a1004000bf2d11acc06361131100000fa9953a60709085a0000007d54a9d30384842c80000037aa54e981c242464000001f54a574c0e9210b2000000fad51574c0e1210b2080000faa52ba6074908588000007d5452ba6074908588400006f5295d303a4844c4000003eaaca9d30384842c80800037aaca9d30384848c8080003dcd336160d902340400001ee75336160d902340500001f54a9d0b05c810b2000000fadad1b0b05c811a2004000fad4d1b0b05c810b2080000f71ad685836408d01000007d556b42c1b2042d0000003dc6b5a160d902340400001bd68d6b42c1b2048dc000003ea9d5a160b902164000001bda8bab42c172044dc000002ee8d7568582e40989a000006a2a7052f4a48468080000350635052ec6484690010003d162d052ec64846880100028c7a5a0a5d8c9089b800000518e49a82976324226e100001f5499b0b06c810b1000000fa94d1b0b05c811a0220000fad4d1b0b05c810b4020000f71499b0b06c811a0220000bf3c9336160d90216e0000017e6aa4cd858364091b8100007d6a68d8582e408590100006bfaaa9d0b05c81193400000bf2d5346c2c172044dc080003eba94d1b0b05c81701620000a326433298e042c00000030a9321994c702160040001af88866531b08c80000005f9446b3018d844c00800028ca221994c6c226004000185aa066b9490858000000614a819b632c21600000018539a0cca63810b1000000de995666031b0898800000518e6833298e044c40000037b15ccc063610b0000000faaa9e6608c908580100005f928eb30464844c4000003ea928eb30464842c8080002fd11acc063610b0000000bf288d66031b085801000051944433298d842c00800028c9321994c70216200000185a9321994c702162040001af5110cca6361191000000bf2b11acc06361131020000d7ab110cca6361511020000deeb1386874909188000006f6ca9d30384844c4000003eb654e981c242622000001bd4ac70d0e1211310000001ae5947481292d232020000dea52ba6074908588000006f7252ba608c909188100005dd2d5d30384846440000037baca9d30384844c4080003ebaca9d3038484c44080002e0e342975c2421c04000003533356161c2420e80400017e4a1b0b05c610b20000001ad4d1b0b05c81072020000bf24a1b0b05c61232020000c2d8d0a5d70908388000005fae6ac2c384848c40000006b4b56161c3020e2000001eefae6ac2c38484a47000002fccc5598232c2262000001af3ebab42c17204647000003ebabd156608c909c0700000616c4c532b84841c40000006b554f330464841c42000028d628eb30464845840100035eb551d6608c908c8e000006bfea94759823242623840001bdb11acc063610b10000001ad4d1b0b05c81071020000bf54d1b0b05c812310200001ad49cb0b0e121071020000d42ad396161c242382c00001affaa4e58587090948e100005faa50d8582e3089881000051aa6a3acc119210e3200000d7fd5346c2c17204647080003eba94a1b0b05c61388620000fa995332866108588000006f4ca9994330844c40000037a654cca19842262000001f55546650e9210b1000000fa95546650e9210b2020000deaaa332874908588000006f55519943a4842c40000037a7ca9994330842c4080003eb7ca999433084641080003eb95519943a484641080002e16260cb59842340400001f0b530658e9211a0200000fabb1aa630cc211a0220000fadb1aa630cc210b2020000fadb1aa630cc210b2020000fa98d531866108588000007d4c6a98c330842c4000003eb5394c61d2421620000017ea8c6a98c330842dc0000037b5394c61d242262000001af46c6a98c3308464d0000035e8d8d531866108c9a000005c1a89832d66108d011000061554c1963a4842c40000030a9989832d661085b800000615a59832d661085901000051932a260cb5984226e040001f536354c619842162040001f536354c619842162040001f53566650cc210b1000000bf3362d4c6198421664000017e4cc5a98c330842dc0000037a527718c330842c40800037b51b1aa630cc210b7020000d79a9ea630cc21191008000bba36c6a98c3308464d080003dc6bb1aa630cc21581620000fabb2a36305c610b4020000fa9b2a36305c610b2020000de9b2a36305c61232020000fa95542e506b610b1080000fa94ac36305d610b1040000fab39550b941ad84c4d0800037a5454d8c171842c4080003ea6c54d8c17184a440200037a52b0d8c175842c4080003ea8db2a36305c611a5220000fa98ac36305d61191008000faa36ca8d8c1718464d080003ea8db2a36305c61195420000e35a9ca630e9210e10040001ad29ca630e921071040000bf23ab8a97042c842ce1000035e75b1aa630cc21291c40000a334a3a5c129210e0220000bf74eacee84330844ce080003ea5af644ee8433084e1c070003eb8d59994330842c2080002fcbe31aa630cc210b3820000d7fd4c6a98c330846470800028cae4638a97042c8439c1900035ff5a8c6a98c330852473800037aaa8cca1d242262000001f551566c0e121191000000faa8ab36070908c88000006e35b1322094968988100006f4a8ab36070908c90100006f4a8ab36070908c90100005f8c6a98c330844c4000002fc6354c61984226200000035b6274b81c2420e2080001462a305dacc21131000000d7ad6274b81c242323800001f5aa2acd81c242320840001f5aa2acd81c242320840001f52a5c6b0cc21191000000c294e2acd81c2421c64000018529c559b03848438c800002ee6a7718c33084644020002ee75b1aa630cc21191c20000dee4ab85d0e121191040000c29754559b03848458c880002fd8d513a5c0e12113b020000
private def guide4_16 : Nat := 0x292000000000004800000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000d000340440100000010000110040000000b2c00804400400000c00009080000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000100000000000000000000000000000000010000000000005a681a0004684011a6846840001220080000022200220002000000000565800
private def word4_17 : Nat := 0x358a8a6330168c80000007d6a2198ccb02320000001f595066332908c80000007d654198cca4232000000177a8866332c08c80000005c3454531980b46400040006b62a298cc05a52000100178d1514c6602d190000400b85c8d06330469480002005c2e8a8319a0b4a40001002e1605418cc05a320000801a8b02a0c6602d310000400fae5652d9b084c40000003ebaa94b66521290000000d450a02d9a0c4640000003eb4280b66831380000000b868a831914b4a400000037b2a14b66521190000000fad8842d9b084c400000037b5410b66521290000000dedaa085b32909480200007d62a296cd842320000001f58a8a5b36109480000005c1282831914b4a400800037ba54198cca42320040001f5b6210b66c21310020000dea345859b2046400000037b1516366c21190000000c2ea858591234640000003eb1516366c21190000000faa345859b204640000003e0a5584ac885a328000001f533216366c21192000000b82c5510b22469490000007b8e5058d9d484c44000002e055184ac885a522000001bd31516366c21191000000d4244510b22469888000005e02b190c8c62320000001bdd5467332908c80000007d6e519acd842320000001f015464322988c80000006a045610c885a320000001f595066332908c80000007d6c419acd84232000000170aa086b30168c80000000d5550435980b46400800037b150ce66c21190000000fad883359b084640000002e1445610c885a320040001f5f320cd66c21190020000fafb1066b36108c80100005c321602d9a0c4c40001002e128501acc05a320000801ee94280d6602d380000400f85950b0b22168c80002006f5c545859b0846400010035ee142c2cd942320000801bd71516166c21190000400c2d950b0b22168c80002007d5c545859b0846400010035ee142c2cd942320000801f0b2a1616442d191000000deda5070b36408c88000006f6d283859b2046440000037aa2a1c2cd84232200000185b2a1616442d191000000faa8a870b36108c88000007d6d283859b204644000003eb9595966c21190000000faeaa56599484640000003ebaa95966521190000000faad65659b084640000003eaa515966c21190000000faca8565994846400000035f0a15966ca1190000000faab0565994846400000037a9582b2cca42320040001f58a8acb36108c80000007d62a2b2cd842320000001f54a515966c21190020000faa8a8acb36108c80100006bf4285659b28464008000351855290c885a320000801bd7aa95966521190000400d46154a4322168c80002007d6275980ba42160000001f58d566031908580000005fa355980c6422600000017e8d566031908980000005f9c4eb3017484680800002fca3acc05d21130000000bf389d6602e908d0100000616a61990ba42160000001f5515ccc063210b1000000faac8d66031c08588000005f9335980c702160000001f5b1aacc063210b1000000d7a66b3018e04640000002fd6355980c642262000001afb1aacc06321511000000fae688ae531c08c800008061744457298d842c0004003eb6355980c642160002001f5b1aacc063210b0000800bf58d566031909180004007d754c33217484640000402fcec4eb3017484680804003eb5475980ba42160001001f552275980ba4216800100185ad114ca63810b0000400fadb11acc063611a0200400faab11acc063610b4000400fad4cd66031c08580002007d558d5660319085a0002005faa66b3018e044c0001002fcec6ab3018c846808010035eac46b3018d85450001003715a80b07531230000000debaa52c170844c000000350c280ba5831310000000deaae334170844c0000002fcaa719a0b842268000001bd4eca5836108580000006f527652c1b0848c400000350c280ba5831190000000ded754a582e108988000006a2b0a02e960c4c44000003eae2b0b05c210b0000000bf38ac2c170848c0000002fd1c56160b842540008001f54e2b0b05c210b0040000bf27158582e109180200007d5c56160b842160000001f54e2b0b05c210b4000000bf38ac2c170844c0000002fcdc56160b8423404000017e4e2b0b05c21134000000fab52c2c174842c0000003ea9a96160ba42168000001f58d4b0b05d210b0040000faa8d4b0b05d210b4040000bf38ac2c170842c0000003eb5c56160b8421620000017eae2b0b05c21231000000fad7158582e108580100007d557158582e1085a0100005fab8ac2c170844c0080002fceb8ac2c170846808800035eab8ac2c17085450080003eb9aae106b810b0000000bf42ab84171844c0000002fd0aae105c61130000000fac2ab84171842c0000003dc7355c20d702340400001f550aae105c610b2000000faa8557082e308590000007d5175c20b902160000001f548bae105c810b2000000bf42ab84171842c0000002fd0aae105c610b0000000fadcd570835c08588000005fac2ab84171844c40000035f6155c20b8c2a22000001f555a2e506b810b4000000faa8557082e308590000005f942ab84171848c8000002fc9175c20b902464000001bd49d36306c81231000000bf38557082e308988000006bdc2ab8417184c44000003eb7355c20d702168000001f5b0aae105c610b2000000bf58557082e309190000007d6c2ab8417184680800003eaa155c20b8c2168000001f075a0e586b211a0200000bf237355c20d70246e000001854ca161a5c810b2000000bf54e155c20b8c226e000001af4ec2ab8417184c4d000003eb5175c20b902168000001f5a8bae105c810b2000000d7e55175c20b902626800001f570aae105c610b1000000bf38557082e309188000007d6a7ab841ae042c4000003dc7ecd570835c0949a000005faa2eb84172044c40000035e9d8557082e308c9a000007d7530aae105c61388600000ded6a33418c842c0000002ef5a8cd06321190000000d406a32290cc4640000003eaab8cd05c21190000000bf2a9c6682e108988000006e13b1900d662160000001bdf5a8cd063210b10000001aa763201acc4640000002efeb519a0c64232200000170a1a8c8a4331191000000c2c4c336970842c0000002fda2acc06b210b0000000fad8d566031908580100005fac6ab3018c844c0080002fd6355980c642260040001854e066d31908580000007d6c6ab3018c842c4000002ee9c0cda6321190000000bf58d566031908988000005fac6ab3018c844c40000030aa30cda5c210b0000000faa89d6602e908588000005f928eb30174844c0080002fcd44eb30174846808800030aa30cda5c210b0000000dea8ae66031908588000005f9646b3018e042c4000002fc9335980c702160040001f5d6355980c642162040001af499acc06381190020000bf6b1aacc06321131020000d7eb1aacc06321511020000decad466831909180002006f6baa52c170844c00010035f2b519a0c642620000801bdcab8cd05c21130000400bf2d538cd05c21134000400def4eca5836108580002007d7dad466831909488000807d7aae334170846400010006ab3560641acc44c4001003dce56a33418c84e008010006b5c56160b8420e00008003556355980c6420e80008017eae2b0b05c21130000400a33ae2b0b05c21160200400bf2b1aacc06321134000400c2e51866d2e108380002000d5655c6682e108380202000d54d538cd05c21074040400ded68d8582e408580002000d554cd66031c08380102005f954cd66031c0898010200519eae2b0b05c21160220400d7a56235980c6c2a28040801f591aae106b210b0000400bf58557082e308980002005fac2ab84171844c0001003eb6155c20b8c2160000801f5b0aae105c610b0000400f7591aae106b211a0200400faab0aae105c610b2000400faab0aae105c610b2000400fad89d7082e108580002007d4d89d7082e108590002006f6c4eb84170842c00010037b6155c20b8c2160000801f5b2355c20d6421620008017e56275c20b842262000801afd6155c20b8c2a22000801f5d5a2e506b810b1000000deead172835c08988000006f7568b941ae044c4000002fcaa65ca0b902262000001bdf5a2e506b810b1000000fafad172835c08c88000007d7d68b941ae04644000003dce355c20d6423404000017e313ae105c210b2000000bf189d7082e108590000007d6c6ab841ac842c4000003eae959c20b902162000001c5d5a0e186b210b1000000bf23a355c20d64216e00000185d5a0e186b21131000000d7976559c20b842326800001af4ee2ab841720464d000003eb6275c20b8421620000017ea8bae105c81131000000d7956275c20b842326800001bdb13ae105c210b1000000ded89d7082e108588000006f6a72b841ac842c4000002fd738d570835909c0b000005dea2eb8417204644000003dc5389d7082e108d19000005fb1513ae105c210bb000000faa35a2e506b810b4000400faa32a2e505c610b2000400bf232a2e505c61232000400ded3532e505c81232000400dee35a2e506b81231000400fad32a2e505c61190400400bf532a2e505c613802004001a9b13ae105c21072000400bf5b0aae105c61232000400faed5a0e186b210d10001001a92ea36305c81072000400bf27ac2ab84171844ce0010035ef5b0aae105c61311c004001ada8bae105c81072000400d7ad6c4eb8417084c470010006baa72b841ac841c4001002fdaa2eb84172044c4001002eeb5b13ae105c21191c00400f76a6c2ab8417184e218010037aa98cd063610b0000000d7d6a3a418c846400000005d518c806b71190000000fae5633818d842c00000006a72b1900d6e22620000017ea9c7482e108580000006f6a319a0c6c2160000001bd4a98cd063610b1000000d7aa9c7482e108c88000000b95463201adc4644000002fd11acc063610b0000000bf446b3018d842c0000003ea9335980c702160040001bdb2ace105c21130020000bf288d66031b08980100005fa155c20b8c216000000185ca066d31b08580000007d4d6b33018e042c40000037b6559c20b8422620000017e39aacc06381131000000faac9d6602ec08580100007d4e4eb30176042c4000003eb564eb30176042c8080002fca275c20b8421600400017e511acc063610b0020000bf289d7082e108588000005f9446b3018d842c4000003eb5266b3018e042c4080002fd544eb84170844c40800035f5446b3018d854440800037b6a71d20b842260000801f5b538e905c21190000400fada547482e308c80002006f6cad474831908988002006bcea9c7482e108c90002007d55a547482e308c90002005fac2ab84171844c0001002fd6155c20b8c22600008003536275c20b8420e4000801854e2a1c2cd842262000801854e2a1c2cd842262000800355ac6ab3018c841c80810038ab38a870b36108988202007d55b11acc06361511040400
private def guide4_17 : Nat := 0x124000000000000000240000000000000000000000000000000008000000000000000001a00068000000000000000001a0000000000000000069a020000585961658012400000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000028000068001a681a000000000000000000000000000000000000000000000000000000680069a068001a001a681a00000000000000000000000000000000001a69a02200800000600886021800000596585965800
private def word4_18 : Nat := 0x1f5aa074b32908c80000006f6a81d2cca42520000001bdaa074b32909480000005de641d2cca42520000001f5aa074b32908c80000007d6a81d2cca42520000001f595066332908c80000000d62a298cc05a520000000358a8a6330169480000005de54198cca42520000001a881506330168c80000006a205418cc05a520000000358a8a6330168c80000007d654298cca42320000001f5950a6332908c80000007d654298cca42320000001f5950a6332908c80000007d755296cca42520000001f58a8b1b36108c80000005f96b296ccc42320000001f599566332908c80000007d62a2c2cd842320000001f58a8b0b36108c80000007ba642c2cd842520000001f58a8b0b36108c80000007d62a2c2cd842320000001f572a76105c21380200000fab898b0d2e109c01000007d62aec20b842520000001f572a76105c21680200000f72b9d8417084640000003dcde42c34b842320400001eed2a76105c21198000000deb2858e97204a40000003eaa54ec20b842528000001f5650b0d2e408c80000006f5ccab8417084e00800003eab155c20b9023280000017e89d7082e109480000007d5175c20b902320000001f5513ae105c21194000000f744eb8417084a400000035f13ae105c21290000000f72b9d8417084a40000003dca54ec20b842528000001ee45d7082e408c80000007d5c4eb8417084e008000035ea275c20b842928000001f57538e906521192000000fad4e3a419484640000003eaeb51d20c642700400001f54ec74831908c80000007b956a3a418c84648000003dcab51d20c642324000001f58d566031908c80000007b9c4eb3019484e00800003eaa2b9980c642522000001f5b1aacc06321291000000faa7733018c84640000003eb6355980c642322000001bdb1aacc06321491000000dec4457298d84a40000002fd1aacc06321290000000fac6ab3018c84640000002fd1aacc06321290000000faa89d6602e9094a0000007d5475980ba42320000001f5513acc05d21194000000f735853298c84a40000003eaa235980c6c25220000017e511acc06361291000000faa7733018c84a40000002fd6355980c642522000001ee58d66031b08c80000007d6c6ab3018c846440000035f6355980c642c22000001f588d66031b08c80000007d6355980c6423200000017e8d566031908c80000005fa355980c642320000001f589d6602e908c80000007bac4eb3017484e00800003eb6275980ba42324000001ee88d66031b08c80000007ba235980c6c2320000001f5511acc06361191000000faa88d66031b08c88000007d4c6ab3018c84644000002fc6355980c642322000001af31aacc06321511000000fab89d66032908c90000007d4c4eb3019484644000003ea6355980c6423220000017e31aacc06321191000000bf18d566031908c88000006f5d52960ca42520000001f55538cd05c21194000000faecd4a5832909188000007d5d52960ca42320000001bdcea94b06521191000000dee754a5832909488000005fb455980ba42520000001779a2acc05d21290004000f749956602e909c00020005fa68ab3017484e00010003eab455980ba42528000001f5750a642e908c80000007b9ccab3017484e00800003eab455980ba42328000001f5513acc05d21294000000f7451d6602e909c00020007b9489d6602e909c20020007d5475980ba42520000001f5513acc05d21291000000bf289d6602e909488000007d528eb3017484a40080003dca28eb3017485a04010003ea9475980ba42320040001ee6a275980ba42700440001f55b455980ba42a28040001f5a567082e408c80000007d4d2b38417204e00800003ea5175c20b902700400001ee45d7082e409480000007d4cab39417084a44000003eb6959c20b902322000001bd48bae105c81491000000fae46bb082e408ca0000007d7235d8417204650000002fc654f4a0b842522000001f5b4a7a105c81191000000dea46bb082e409488000007d6cab39417084a50000003ea5942c34b902700400001f5a8bae105c81194000000faac557082e4094a0000005f9572ace505c21294600000fa9650b0d2e409c01000007d562ca161a5c81194600000bf3eb155c20b90253c000001f5a8bae105c81294000000fa945d7082e409c01000005fbe48bae105c8129e000000fab650b0d2e409488000005f922eb8417204a44000003ea5579ca0b8425220000017768cab39417084a74000003eb5175c20b902322000001eec9b2858697204674000003eb5145d7082e40b419000006f6951d20c6c2320000001f548d8e906361192000000f752a3a418d84640000003eb7551e20c6c23220000017e3538cd05c21191000000deda5474831b08c88000007d755dc20b902320000001f5a567082e408c80000007d6a2eb8417204e00010003ea6a79c20b902700400001f5513acc05d21190020000faa45d7082e408c80100007d4c4eb3017484644000003eaaa79c20b902322000001eea9475980ba42700440001f532275980ba42322080001bd49175c20b902924040001f5ad466831908c80000006f554e33419884644000003ebeb519a0c642522000001f5ad466831908c80000007d7d6a33418c84644000003ebeb519a0c642322000001f5ae2b0b05c21291000000f738ac2c17084640000003eb5c56160b842322000001f5ae2b0b05c21191000000faa51886d2e108c80100007b9a51886d2e109c01100005f9c56160b842160000001bdae2b0b05c210b0020000fad7158582e108c80100006f757158582e108c88100006f757158582e10a488100007d7541c30ba42520000001ee9567082e108c80000007bb155c20b902320000001eea567082e409480000007176a8386174842c4000003eb6559c20b842322000001f5b8aae105c81191000000f744eb8417084a40000003eaa275c20b8423220000017e89d7082e108580000007ba275c20b842520000001f54ab0e185d21291000000f7289d7082e108c88000006bd44eb8417085244000003eb654ec20b842322000001f54ac76105d21191000000f76953b082e109488000007bb4a9d8417084644000003dda54ec20b842322000001f56ea16185d21190200000fab953b082e109c01000006f73a858617484644000003eafe750b0c2e908c8b000007bb272a76105c2119d000000dee558b0c2e908c88000007bb3513161a5c2119d000000bf3573b082e108588000007b9ab9d8417084644000003dc5d790b0d2e10a499000007d73b2a76105c21389200000
private def guide4_18 : Nat := 0x22888a200000000000000000222200026000260007879e0001a1a6800000001a1a0596165859600000000000000000000000000000002222880000000000000000000000000000000000000000000022228800000000000000000000000000000000000000000000000000000000000000000000aa02a800a00000001e79e000000002800068001a681a000069a00000000000000000000001a001a1a000680069a0680001a681658596585965800
private def word4_19 : Nat := 0xfad459b033604640000002fd9306c8cda1290000000bba641b233684a40000002eea166c0cda1290000000bbc459b033684a40000003eb5166c0cd81490000000bf350b36066d09880002007d754c1b233484c40001003eaeb40d919a42520000801bd75a06c8cd21290000400bf350b36066d09480002005f9c459b033684a40001003eaea2cd819b02c20000801ee31394866508c80000007d4a625359902320000001f5b9094c66b08c80000007d4aae5219902920000001f57627290cc21190000400fabb1394866108c80002007d6a8c4a6b3084640001003dcec4e5219842320000801af7627290cc21490000400
private def guide4_19 : Nat := 0x200000002a0aaa02a00000026981e7879e0080002000043cf013cf004d0000040000842cb021658596580965800
private def word4_20 : Nat := 0x37b5106c8cd61490000000
private def guide4_20 : Nat := 0x1001303cf03cf0f3c02c0842cb021658596580965800

private theorem shape4 : profileOK (outerLines 4) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame4 : frameOK (outerLines 4) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry4 : rules4.all (fun rs => rs.all (ruleOK (outerLines 4))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq4 : walk rules4 6 (root (outerLines 4)) = jobs4 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_0 : verifyJob rules4 jobs4[0]! guide4_0 word4_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_1 : verifyJob rules4 jobs4[1]! guide4_1 word4_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_2 : verifyJob rules4 jobs4[2]! guide4_2 word4_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_3 : verifyJob rules4 jobs4[3]! guide4_3 word4_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_4 : verifyJob rules4 jobs4[4]! guide4_4 word4_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_5 : verifyJob rules4 jobs4[5]! guide4_5 word4_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_6 : verifyJob rules4 jobs4[6]! guide4_6 word4_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_7 : verifyJob rules4 jobs4[7]! guide4_7 word4_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_8 : verifyJob rules4 jobs4[8]! guide4_8 word4_8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_9 : verifyJob rules4 jobs4[9]! guide4_9 word4_9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_10 : verifyJob rules4 jobs4[10]! guide4_10 word4_10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_11 : verifyJob rules4 jobs4[11]! guide4_11 word4_11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_12 : verifyJob rules4 jobs4[12]! guide4_12 word4_12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_13 : verifyJob rules4 jobs4[13]! guide4_13 word4_13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_14 : verifyJob rules4 jobs4[14]! guide4_14 word4_14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_15 : verifyJob rules4 jobs4[15]! guide4_15 word4_15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_16 : verifyJob rules4 jobs4[16]! guide4_16 word4_16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_17 : verifyJob rules4 jobs4[17]! guide4_17 word4_17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_18 : verifyJob rules4 jobs4[18]! guide4_18 word4_18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_19 : verifyJob rules4 jobs4[19]! guide4_19 word4_19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok4_20 : verifyJob rules4 jobs4[20]! guide4_20 word4_20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified4 : ∀ s ∈ jobs4, ∃ g w, verifyJob rules4 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 21 at hj
  interval_cases j
  · exact ⟨guide4_0, word4_0, ok4_0⟩
  · exact ⟨guide4_1, word4_1, ok4_1⟩
  · exact ⟨guide4_2, word4_2, ok4_2⟩
  · exact ⟨guide4_3, word4_3, ok4_3⟩
  · exact ⟨guide4_4, word4_4, ok4_4⟩
  · exact ⟨guide4_5, word4_5, ok4_5⟩
  · exact ⟨guide4_6, word4_6, ok4_6⟩
  · exact ⟨guide4_7, word4_7, ok4_7⟩
  · exact ⟨guide4_8, word4_8, ok4_8⟩
  · exact ⟨guide4_9, word4_9, ok4_9⟩
  · exact ⟨guide4_10, word4_10, ok4_10⟩
  · exact ⟨guide4_11, word4_11, ok4_11⟩
  · exact ⟨guide4_12, word4_12, ok4_12⟩
  · exact ⟨guide4_13, word4_13, ok4_13⟩
  · exact ⟨guide4_14, word4_14, ok4_14⟩
  · exact ⟨guide4_15, word4_15, ok4_15⟩
  · exact ⟨guide4_16, word4_16, ok4_16⟩
  · exact ⟨guide4_17, word4_17, ok4_17⟩
  · exact ⟨guide4_18, word4_18, ok4_18⟩
  · exact ⟨guide4_19, word4_19, ok4_19⟩
  · exact ⟨guide4_20, word4_20, ok4_20⟩

private theorem prove4 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 4) f) → ∃ colors, checkColors (blocks (outerLines 4) f) colors = true :=
  verified_profile shape4 frame4 symmetry4 jobEq4 verified4 f

private def r5_1 : Rule := ⟨0xab9876543210, [0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12]⟩
private def r5_2 : Rule := ⟨0xb9a876543210, [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13]⟩
private def r5_3 : Rule := ⟨0x9ba876543210, [0, 1, 2, 4, 5, 3, 6, 8, 9, 7, 10, 12, 13, 11]⟩
private def r5_4 : Rule := ⟨0xa9b876543210, [0, 1, 2, 5, 3, 4, 6, 9, 7, 8, 10, 13, 11, 12]⟩
private def r5_5 : Rule := ⟨0x9ab876543210, [0, 1, 2, 5, 4, 3, 6, 9, 8, 7, 10, 13, 12, 11]⟩
private def r5_6 : Rule := ⟨0xba8976543210, [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13]⟩
private def r5_7 : Rule := ⟨0xab8976543210, [0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12]⟩
private def r5_8 : Rule := ⟨0xb8a976543210, [0, 1, 3, 4, 2, 5, 7, 8, 6, 9, 11, 12, 10, 13]⟩
private def r5_9 : Rule := ⟨0x8ba976543210, [0, 1, 3, 4, 5, 2, 7, 8, 9, 6, 11, 12, 13, 10]⟩
private def r5_10 : Rule := ⟨0xa8b976543210, [0, 1, 3, 5, 2, 4, 7, 9, 6, 8, 11, 13, 10, 12]⟩
private def r5_11 : Rule := ⟨0x8ab976543210, [0, 1, 3, 5, 4, 2, 7, 9, 8, 6, 11, 13, 12, 10]⟩
private def r5_12 : Rule := ⟨0xb98a76543210, [0, 1, 4, 2, 3, 5, 8, 6, 7, 9, 12, 10, 11, 13]⟩
private def r5_13 : Rule := ⟨0x9b8a76543210, [0, 1, 4, 2, 5, 3, 8, 6, 9, 7, 12, 10, 13, 11]⟩
private def r5_14 : Rule := ⟨0xb89a76543210, [0, 1, 4, 3, 2, 5, 8, 7, 6, 9, 12, 11, 10, 13]⟩
private def r5_15 : Rule := ⟨0x8b9a76543210, [0, 1, 4, 3, 5, 2, 8, 7, 9, 6, 12, 11, 13, 10]⟩
private def r5_16 : Rule := ⟨0x98ba76543210, [0, 1, 4, 5, 2, 3, 8, 9, 6, 7, 12, 13, 10, 11]⟩
private def r5_17 : Rule := ⟨0x89ba76543210, [0, 1, 4, 5, 3, 2, 8, 9, 7, 6, 12, 13, 11, 10]⟩
private def r5_18 : Rule := ⟨0xa98b76543210, [0, 1, 5, 2, 3, 4, 9, 6, 7, 8, 13, 10, 11, 12]⟩
private def r5_19 : Rule := ⟨0x9a8b76543210, [0, 1, 5, 2, 4, 3, 9, 6, 8, 7, 13, 10, 12, 11]⟩
private def r5_20 : Rule := ⟨0xa89b76543210, [0, 1, 5, 3, 2, 4, 9, 7, 6, 8, 13, 11, 10, 12]⟩
private def r5_21 : Rule := ⟨0x8a9b76543210, [0, 1, 5, 3, 4, 2, 9, 7, 8, 6, 13, 11, 12, 10]⟩
private def r5_22 : Rule := ⟨0x98ab76543210, [0, 1, 5, 4, 2, 3, 9, 8, 6, 7, 13, 12, 10, 11]⟩
private def r5_23 : Rule := ⟨0x89ab76543210, [0, 1, 5, 4, 3, 2, 9, 8, 7, 6, 13, 12, 11, 10]⟩
private def r5_24 : Rule := ⟨0xba9867543210, [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9]⟩
private def r5_25 : Rule := ⟨0xab9867543210, [0, 1, 2, 3, 5, 4, 10, 11, 13, 12, 6, 7, 9, 8]⟩
private def r5_26 : Rule := ⟨0xb9a867543210, [0, 1, 2, 4, 3, 5, 10, 12, 11, 13, 6, 8, 7, 9]⟩
private def r5_27 : Rule := ⟨0x9ba867543210, [0, 1, 2, 4, 5, 3, 10, 12, 13, 11, 6, 8, 9, 7]⟩
private def r5_28 : Rule := ⟨0xa9b867543210, [0, 1, 2, 5, 3, 4, 10, 13, 11, 12, 6, 9, 7, 8]⟩
private def r5_29 : Rule := ⟨0x9ab867543210, [0, 1, 2, 5, 4, 3, 10, 13, 12, 11, 6, 9, 8, 7]⟩
private def r5_30 : Rule := ⟨0xba8967543210, [0, 1, 3, 2, 4, 5, 11, 10, 12, 13, 7, 6, 8, 9]⟩
private def r5_31 : Rule := ⟨0xab8967543210, [0, 1, 3, 2, 5, 4, 11, 10, 13, 12, 7, 6, 9, 8]⟩
private def r5_32 : Rule := ⟨0xb8a967543210, [0, 1, 3, 4, 2, 5, 11, 12, 10, 13, 7, 8, 6, 9]⟩
private def r5_33 : Rule := ⟨0x8ba967543210, [0, 1, 3, 4, 5, 2, 11, 12, 13, 10, 7, 8, 9, 6]⟩
private def r5_34 : Rule := ⟨0xa8b967543210, [0, 1, 3, 5, 2, 4, 11, 13, 10, 12, 7, 9, 6, 8]⟩
private def r5_35 : Rule := ⟨0x8ab967543210, [0, 1, 3, 5, 4, 2, 11, 13, 12, 10, 7, 9, 8, 6]⟩
private def r5_36 : Rule := ⟨0xb98a67543210, [0, 1, 4, 2, 3, 5, 12, 10, 11, 13, 8, 6, 7, 9]⟩
private def r5_37 : Rule := ⟨0x9b8a67543210, [0, 1, 4, 2, 5, 3, 12, 10, 13, 11, 8, 6, 9, 7]⟩
private def r5_38 : Rule := ⟨0xb89a67543210, [0, 1, 4, 3, 2, 5, 12, 11, 10, 13, 8, 7, 6, 9]⟩
private def r5_39 : Rule := ⟨0x8b9a67543210, [0, 1, 4, 3, 5, 2, 12, 11, 13, 10, 8, 7, 9, 6]⟩
private def r5_40 : Rule := ⟨0x98ba67543210, [0, 1, 4, 5, 2, 3, 12, 13, 10, 11, 8, 9, 6, 7]⟩
private def r5_41 : Rule := ⟨0x89ba67543210, [0, 1, 4, 5, 3, 2, 12, 13, 11, 10, 8, 9, 7, 6]⟩
private def r5_42 : Rule := ⟨0xa98b67543210, [0, 1, 5, 2, 3, 4, 13, 10, 11, 12, 9, 6, 7, 8]⟩
private def r5_43 : Rule := ⟨0x9a8b67543210, [0, 1, 5, 2, 4, 3, 13, 10, 12, 11, 9, 6, 8, 7]⟩
private def r5_44 : Rule := ⟨0xa89b67543210, [0, 1, 5, 3, 2, 4, 13, 11, 10, 12, 9, 7, 6, 8]⟩
private def r5_45 : Rule := ⟨0x8a9b67543210, [0, 1, 5, 3, 4, 2, 13, 11, 12, 10, 9, 7, 8, 6]⟩
private def r5_46 : Rule := ⟨0x98ab67543210, [0, 1, 5, 4, 2, 3, 13, 12, 10, 11, 9, 8, 6, 7]⟩
private def r5_47 : Rule := ⟨0x89ab67543210, [0, 1, 5, 4, 3, 2, 13, 12, 11, 10, 9, 8, 7, 6]⟩
private def r5_48 : Rule := ⟨0xba9875643210, [0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13]⟩
private def r5_49 : Rule := ⟨0xab9875643210, [0, 1, 6, 7, 9, 8, 2, 3, 5, 4, 10, 11, 13, 12]⟩
private def r5_50 : Rule := ⟨0xb9a875643210, [0, 1, 6, 8, 7, 9, 2, 4, 3, 5, 10, 12, 11, 13]⟩
private def r5_51 : Rule := ⟨0x9ba875643210, [0, 1, 6, 8, 9, 7, 2, 4, 5, 3, 10, 12, 13, 11]⟩
private def r5_52 : Rule := ⟨0xa9b875643210, [0, 1, 6, 9, 7, 8, 2, 5, 3, 4, 10, 13, 11, 12]⟩
private def r5_53 : Rule := ⟨0x9ab875643210, [0, 1, 6, 9, 8, 7, 2, 5, 4, 3, 10, 13, 12, 11]⟩
private def r5_54 : Rule := ⟨0xba8975643210, [0, 1, 7, 6, 8, 9, 3, 2, 4, 5, 11, 10, 12, 13]⟩
private def r5_55 : Rule := ⟨0xab8975643210, [0, 1, 7, 6, 9, 8, 3, 2, 5, 4, 11, 10, 13, 12]⟩
private def r5_56 : Rule := ⟨0xb8a975643210, [0, 1, 7, 8, 6, 9, 3, 4, 2, 5, 11, 12, 10, 13]⟩
private def r5_57 : Rule := ⟨0x8ba975643210, [0, 1, 7, 8, 9, 6, 3, 4, 5, 2, 11, 12, 13, 10]⟩
private def r5_58 : Rule := ⟨0xa8b975643210, [0, 1, 7, 9, 6, 8, 3, 5, 2, 4, 11, 13, 10, 12]⟩
private def r5_59 : Rule := ⟨0x8ab975643210, [0, 1, 7, 9, 8, 6, 3, 5, 4, 2, 11, 13, 12, 10]⟩
private def r5_60 : Rule := ⟨0xb98a75643210, [0, 1, 8, 6, 7, 9, 4, 2, 3, 5, 12, 10, 11, 13]⟩
private def r5_61 : Rule := ⟨0x9b8a75643210, [0, 1, 8, 6, 9, 7, 4, 2, 5, 3, 12, 10, 13, 11]⟩
private def r5_62 : Rule := ⟨0xb89a75643210, [0, 1, 8, 7, 6, 9, 4, 3, 2, 5, 12, 11, 10, 13]⟩
private def r5_63 : Rule := ⟨0x8b9a75643210, [0, 1, 8, 7, 9, 6, 4, 3, 5, 2, 12, 11, 13, 10]⟩
private def r5_64 : Rule := ⟨0x98ba75643210, [0, 1, 8, 9, 6, 7, 4, 5, 2, 3, 12, 13, 10, 11]⟩
private def r5_65 : Rule := ⟨0x89ba75643210, [0, 1, 8, 9, 7, 6, 4, 5, 3, 2, 12, 13, 11, 10]⟩
private def r5_66 : Rule := ⟨0xa98b75643210, [0, 1, 9, 6, 7, 8, 5, 2, 3, 4, 13, 10, 11, 12]⟩
private def r5_67 : Rule := ⟨0x9a8b75643210, [0, 1, 9, 6, 8, 7, 5, 2, 4, 3, 13, 10, 12, 11]⟩
private def r5_68 : Rule := ⟨0xa89b75643210, [0, 1, 9, 7, 6, 8, 5, 3, 2, 4, 13, 11, 10, 12]⟩
private def r5_69 : Rule := ⟨0x8a9b75643210, [0, 1, 9, 7, 8, 6, 5, 3, 4, 2, 13, 11, 12, 10]⟩
private def r5_70 : Rule := ⟨0x98ab75643210, [0, 1, 9, 8, 6, 7, 5, 4, 2, 3, 13, 12, 10, 11]⟩
private def r5_71 : Rule := ⟨0x89ab75643210, [0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 13, 12, 11, 10]⟩
private def r5_72 : Rule := ⟨0xba9857643210, [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5]⟩
private def r5_73 : Rule := ⟨0xab9857643210, [0, 1, 6, 7, 9, 8, 10, 11, 13, 12, 2, 3, 5, 4]⟩
private def r5_74 : Rule := ⟨0xb9a857643210, [0, 1, 6, 8, 7, 9, 10, 12, 11, 13, 2, 4, 3, 5]⟩
private def r5_75 : Rule := ⟨0x9ba857643210, [0, 1, 6, 8, 9, 7, 10, 12, 13, 11, 2, 4, 5, 3]⟩
private def r5_76 : Rule := ⟨0xa9b857643210, [0, 1, 6, 9, 7, 8, 10, 13, 11, 12, 2, 5, 3, 4]⟩
private def r5_77 : Rule := ⟨0x9ab857643210, [0, 1, 6, 9, 8, 7, 10, 13, 12, 11, 2, 5, 4, 3]⟩
private def r5_78 : Rule := ⟨0xba8957643210, [0, 1, 7, 6, 8, 9, 11, 10, 12, 13, 3, 2, 4, 5]⟩
private def r5_79 : Rule := ⟨0xab8957643210, [0, 1, 7, 6, 9, 8, 11, 10, 13, 12, 3, 2, 5, 4]⟩
private def r5_80 : Rule := ⟨0xb8a957643210, [0, 1, 7, 8, 6, 9, 11, 12, 10, 13, 3, 4, 2, 5]⟩
private def r5_81 : Rule := ⟨0x8ba957643210, [0, 1, 7, 8, 9, 6, 11, 12, 13, 10, 3, 4, 5, 2]⟩
private def r5_82 : Rule := ⟨0xa8b957643210, [0, 1, 7, 9, 6, 8, 11, 13, 10, 12, 3, 5, 2, 4]⟩
private def r5_83 : Rule := ⟨0x8ab957643210, [0, 1, 7, 9, 8, 6, 11, 13, 12, 10, 3, 5, 4, 2]⟩
private def r5_84 : Rule := ⟨0xb98a57643210, [0, 1, 8, 6, 7, 9, 12, 10, 11, 13, 4, 2, 3, 5]⟩
private def r5_85 : Rule := ⟨0x9b8a57643210, [0, 1, 8, 6, 9, 7, 12, 10, 13, 11, 4, 2, 5, 3]⟩
private def r5_86 : Rule := ⟨0xb89a57643210, [0, 1, 8, 7, 6, 9, 12, 11, 10, 13, 4, 3, 2, 5]⟩
private def r5_87 : Rule := ⟨0x8b9a57643210, [0, 1, 8, 7, 9, 6, 12, 11, 13, 10, 4, 3, 5, 2]⟩
private def r5_88 : Rule := ⟨0x98ba57643210, [0, 1, 8, 9, 6, 7, 12, 13, 10, 11, 4, 5, 2, 3]⟩
private def r5_89 : Rule := ⟨0x89ba57643210, [0, 1, 8, 9, 7, 6, 12, 13, 11, 10, 4, 5, 3, 2]⟩
private def r5_90 : Rule := ⟨0xa98b57643210, [0, 1, 9, 6, 7, 8, 13, 10, 11, 12, 5, 2, 3, 4]⟩
private def r5_91 : Rule := ⟨0x9a8b57643210, [0, 1, 9, 6, 8, 7, 13, 10, 12, 11, 5, 2, 4, 3]⟩
private def r5_92 : Rule := ⟨0xa89b57643210, [0, 1, 9, 7, 6, 8, 13, 11, 10, 12, 5, 3, 2, 4]⟩
private def r5_93 : Rule := ⟨0x8a9b57643210, [0, 1, 9, 7, 8, 6, 13, 11, 12, 10, 5, 3, 4, 2]⟩
private def r5_94 : Rule := ⟨0x98ab57643210, [0, 1, 9, 8, 6, 7, 13, 12, 10, 11, 5, 4, 2, 3]⟩
private def r5_95 : Rule := ⟨0x89ab57643210, [0, 1, 9, 8, 7, 6, 13, 12, 11, 10, 5, 4, 3, 2]⟩
private def r5_96 : Rule := ⟨0xba9865743210, [0, 1, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9]⟩
private def r5_97 : Rule := ⟨0xab9865743210, [0, 1, 10, 11, 13, 12, 2, 3, 5, 4, 6, 7, 9, 8]⟩
private def r5_98 : Rule := ⟨0xb9a865743210, [0, 1, 10, 12, 11, 13, 2, 4, 3, 5, 6, 8, 7, 9]⟩
private def r5_99 : Rule := ⟨0x9ba865743210, [0, 1, 10, 12, 13, 11, 2, 4, 5, 3, 6, 8, 9, 7]⟩
private def r5_100 : Rule := ⟨0xa9b865743210, [0, 1, 10, 13, 11, 12, 2, 5, 3, 4, 6, 9, 7, 8]⟩
private def r5_101 : Rule := ⟨0x9ab865743210, [0, 1, 10, 13, 12, 11, 2, 5, 4, 3, 6, 9, 8, 7]⟩
private def r5_102 : Rule := ⟨0xba8965743210, [0, 1, 11, 10, 12, 13, 3, 2, 4, 5, 7, 6, 8, 9]⟩
private def r5_103 : Rule := ⟨0xab8965743210, [0, 1, 11, 10, 13, 12, 3, 2, 5, 4, 7, 6, 9, 8]⟩
private def r5_104 : Rule := ⟨0xb8a965743210, [0, 1, 11, 12, 10, 13, 3, 4, 2, 5, 7, 8, 6, 9]⟩
private def r5_105 : Rule := ⟨0x8ba965743210, [0, 1, 11, 12, 13, 10, 3, 4, 5, 2, 7, 8, 9, 6]⟩
private def r5_106 : Rule := ⟨0xa8b965743210, [0, 1, 11, 13, 10, 12, 3, 5, 2, 4, 7, 9, 6, 8]⟩
private def r5_107 : Rule := ⟨0x8ab965743210, [0, 1, 11, 13, 12, 10, 3, 5, 4, 2, 7, 9, 8, 6]⟩
private def r5_108 : Rule := ⟨0xb98a65743210, [0, 1, 12, 10, 11, 13, 4, 2, 3, 5, 8, 6, 7, 9]⟩
private def r5_109 : Rule := ⟨0x9b8a65743210, [0, 1, 12, 10, 13, 11, 4, 2, 5, 3, 8, 6, 9, 7]⟩
private def r5_110 : Rule := ⟨0xb89a65743210, [0, 1, 12, 11, 10, 13, 4, 3, 2, 5, 8, 7, 6, 9]⟩
private def r5_111 : Rule := ⟨0x8b9a65743210, [0, 1, 12, 11, 13, 10, 4, 3, 5, 2, 8, 7, 9, 6]⟩
private def r5_112 : Rule := ⟨0x98ba65743210, [0, 1, 12, 13, 10, 11, 4, 5, 2, 3, 8, 9, 6, 7]⟩
private def r5_113 : Rule := ⟨0x89ba65743210, [0, 1, 12, 13, 11, 10, 4, 5, 3, 2, 8, 9, 7, 6]⟩
private def r5_114 : Rule := ⟨0xa98b65743210, [0, 1, 13, 10, 11, 12, 5, 2, 3, 4, 9, 6, 7, 8]⟩
private def r5_115 : Rule := ⟨0x9a8b65743210, [0, 1, 13, 10, 12, 11, 5, 2, 4, 3, 9, 6, 8, 7]⟩
private def r5_116 : Rule := ⟨0xa89b65743210, [0, 1, 13, 11, 10, 12, 5, 3, 2, 4, 9, 7, 6, 8]⟩
private def r5_117 : Rule := ⟨0x8a9b65743210, [0, 1, 13, 11, 12, 10, 5, 3, 4, 2, 9, 7, 8, 6]⟩
private def r5_118 : Rule := ⟨0x98ab65743210, [0, 1, 13, 12, 10, 11, 5, 4, 2, 3, 9, 8, 6, 7]⟩
private def r5_119 : Rule := ⟨0x89ab65743210, [0, 1, 13, 12, 11, 10, 5, 4, 3, 2, 9, 8, 7, 6]⟩
private def r5_120 : Rule := ⟨0xba9856743210, [0, 1, 10, 11, 12, 13, 6, 7, 8, 9, 2, 3, 4, 5]⟩
private def r5_121 : Rule := ⟨0xab9856743210, [0, 1, 10, 11, 13, 12, 6, 7, 9, 8, 2, 3, 5, 4]⟩
private def r5_122 : Rule := ⟨0xb9a856743210, [0, 1, 10, 12, 11, 13, 6, 8, 7, 9, 2, 4, 3, 5]⟩
private def r5_123 : Rule := ⟨0x9ba856743210, [0, 1, 10, 12, 13, 11, 6, 8, 9, 7, 2, 4, 5, 3]⟩
private def r5_124 : Rule := ⟨0xa9b856743210, [0, 1, 10, 13, 11, 12, 6, 9, 7, 8, 2, 5, 3, 4]⟩
private def r5_125 : Rule := ⟨0x9ab856743210, [0, 1, 10, 13, 12, 11, 6, 9, 8, 7, 2, 5, 4, 3]⟩
private def r5_126 : Rule := ⟨0xba8956743210, [0, 1, 11, 10, 12, 13, 7, 6, 8, 9, 3, 2, 4, 5]⟩
private def r5_127 : Rule := ⟨0xab8956743210, [0, 1, 11, 10, 13, 12, 7, 6, 9, 8, 3, 2, 5, 4]⟩
private def r5_128 : Rule := ⟨0xb8a956743210, [0, 1, 11, 12, 10, 13, 7, 8, 6, 9, 3, 4, 2, 5]⟩
private def r5_129 : Rule := ⟨0x8ba956743210, [0, 1, 11, 12, 13, 10, 7, 8, 9, 6, 3, 4, 5, 2]⟩
private def r5_130 : Rule := ⟨0xa8b956743210, [0, 1, 11, 13, 10, 12, 7, 9, 6, 8, 3, 5, 2, 4]⟩
private def r5_131 : Rule := ⟨0x8ab956743210, [0, 1, 11, 13, 12, 10, 7, 9, 8, 6, 3, 5, 4, 2]⟩
private def r5_132 : Rule := ⟨0xb98a56743210, [0, 1, 12, 10, 11, 13, 8, 6, 7, 9, 4, 2, 3, 5]⟩
private def r5_133 : Rule := ⟨0x9b8a56743210, [0, 1, 12, 10, 13, 11, 8, 6, 9, 7, 4, 2, 5, 3]⟩
private def r5_134 : Rule := ⟨0xb89a56743210, [0, 1, 12, 11, 10, 13, 8, 7, 6, 9, 4, 3, 2, 5]⟩
private def r5_135 : Rule := ⟨0x8b9a56743210, [0, 1, 12, 11, 13, 10, 8, 7, 9, 6, 4, 3, 5, 2]⟩
private def r5_136 : Rule := ⟨0x98ba56743210, [0, 1, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3]⟩
private def r5_137 : Rule := ⟨0x89ba56743210, [0, 1, 12, 13, 11, 10, 8, 9, 7, 6, 4, 5, 3, 2]⟩
private def r5_138 : Rule := ⟨0xa98b56743210, [0, 1, 13, 10, 11, 12, 9, 6, 7, 8, 5, 2, 3, 4]⟩
private def r5_139 : Rule := ⟨0x9a8b56743210, [0, 1, 13, 10, 12, 11, 9, 6, 8, 7, 5, 2, 4, 3]⟩
private def r5_140 : Rule := ⟨0xa89b56743210, [0, 1, 13, 11, 10, 12, 9, 7, 6, 8, 5, 3, 2, 4]⟩
private def r5_141 : Rule := ⟨0x8a9b56743210, [0, 1, 13, 11, 12, 10, 9, 7, 8, 6, 5, 3, 4, 2]⟩
private def r5_142 : Rule := ⟨0x98ab56743210, [0, 1, 13, 12, 10, 11, 9, 8, 6, 7, 5, 4, 2, 3]⟩
private def r5_143 : Rule := ⟨0x89ab56743210, [0, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]⟩
private def rules5 : SplitRules := [
  [],
  [],
  [],
  [],
  [r5_6],
  [r5_2, r5_6, r5_8, r5_12, r5_14],
  [r5_1, r5_2, r5_3, r5_4, r5_5, r5_6, r5_7, r5_8, r5_9, r5_10, r5_11, r5_12, r5_13, r5_14, r5_15, r5_16, r5_17, r5_18, r5_19, r5_20, r5_21, r5_22, r5_23],
  [r5_1, r5_2, r5_3, r5_4, r5_5],
  [r5_1, r5_6, r5_7],
  [r5_2, r5_6, r5_8, r5_12, r5_14],
  [r5_1, r5_2, r5_3, r5_4, r5_5, r5_6, r5_7, r5_8, r5_9, r5_10, r5_11, r5_12, r5_13, r5_14, r5_15, r5_16, r5_17, r5_18, r5_19, r5_20, r5_21, r5_22, r5_23, r5_48, r5_49, r5_50, r5_51, r5_52, r5_53, r5_54, r5_55, r5_56, r5_57, r5_58, r5_59, r5_60, r5_61, r5_62, r5_63, r5_64, r5_65, r5_66, r5_67, r5_68, r5_69, r5_70, r5_71],
  [r5_1, r5_2, r5_3, r5_4, r5_5, r5_48, r5_49, r5_50, r5_51, r5_52, r5_53],
  [r5_1, r5_6, r5_7, r5_48, r5_49, r5_54, r5_55],
  [r5_2, r5_6, r5_8, r5_12, r5_14, r5_48, r5_50, r5_54, r5_56, r5_60, r5_62],
  [r5_1, r5_2, r5_3, r5_4, r5_5, r5_6, r5_7, r5_8, r5_9, r5_10, r5_11, r5_12, r5_13, r5_14, r5_15, r5_16, r5_17, r5_18, r5_19, r5_20, r5_21, r5_22, r5_23, r5_24, r5_25, r5_26, r5_27, r5_28, r5_29, r5_30, r5_31, r5_32, r5_33, r5_34, r5_35, r5_36, r5_37, r5_38, r5_39, r5_40, r5_41, r5_42, r5_43, r5_44, r5_45, r5_46, r5_47, r5_48, r5_49, r5_50, r5_51, r5_52, r5_53, r5_54, r5_55, r5_56, r5_57, r5_58, r5_59, r5_60, r5_61, r5_62, r5_63, r5_64, r5_65, r5_66, r5_67, r5_68, r5_69, r5_70, r5_71, r5_72, r5_73, r5_74, r5_75, r5_76, r5_77, r5_78, r5_79, r5_80, r5_81, r5_82, r5_83, r5_84, r5_85, r5_86, r5_87, r5_88, r5_89, r5_90, r5_91, r5_92, r5_93, r5_94, r5_95, r5_96, r5_97, r5_98, r5_99, r5_100, r5_101, r5_102, r5_103, r5_104, r5_105, r5_106, r5_107, r5_108, r5_109, r5_110, r5_111, r5_112, r5_113, r5_114, r5_115, r5_116, r5_117, r5_118, r5_119, r5_120, r5_121, r5_122, r5_123, r5_124, r5_125, r5_126, r5_127, r5_128, r5_129, r5_130, r5_131, r5_132, r5_133, r5_134, r5_135, r5_136, r5_137, r5_138, r5_139, r5_140, r5_141, r5_142, r5_143]
]

private def jobs5 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2080, 1056, 544, 288, 3840, 224], 7, 2, 4064⟩,
  ⟨[0, 0, 0, 0, 0, 1], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2081, 1056, 544, 288, 3840, 224], 9, 3, 4064⟩,
  ⟨[0, 0, 0, 0, 1, 2], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2082, 1057, 544, 288, 3840, 224], 11, 4, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 3], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2084, 1058, 545, 288, 3840, 224], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 4], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2088, 1060, 546, 289, 3840, 224], 15, 6, 4064⟩,
  ⟨[1, 0, 0, 0, 0, 0], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2080, 1056, 544, 288, 3840, 225], 10, 2, 4064⟩,
  ⟨[1, 0, 0, 0, 0, 2], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2082, 1056, 544, 288, 3840, 225], 12, 3, 4064⟩,
  ⟨[1, 0, 0, 0, 2, 3], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2084, 1058, 544, 288, 3840, 225], 14, 4, 4064⟩,
  ⟨[1, 0, 0, 2, 3, 4], [320, 576, 1088, 2112, 384, 640, 1152, 2176], [2088, 1060, 546, 288, 3840, 225], 16, 5, 4064⟩
]

private def word5_0 : Nat := 0x1ee951662a8b00c80000007d626598942c0320000001f5ce145a91320190200000fafd1325a8e140190200001fae88b2d451900c81000007d7e88b2d451901481020007d7788b2d451902481020007d728596a44c80640800003dcd588b2d451900cc9000007d7750b2d489901481020007d7e50b2d489900c81000407bb2b1165a8a320193200000fae6d1a5a8a320190200008f765622cb514640526400001f5c942cb522640320440001f5f9c44a8e1680320408001f5f738514e42980640a00203ebd5ce225471940190301001fafba14ca713840320600101f5dd18da323440320408001776ae8536a14cc02199020007d77a626d430b40190205000bbb56650b6a185a021b1100407d7750b6a185a00c81020005dd6b942da861680466408001eed7a9542da861680c21cc8001f5bf266151b8880644010007dd8dae145390a600b3220000fa9faa66151b8880650010223ebd645c2a38d100c81100405dd3bac2d346270810cc811003dc9da8b8d4319400b3220000f76bd6a8b8d431940490e64000bbe76e31a68c8d101199100406f5f391ada30b880324008803af37569d2538cc40133204008f76bcaae225388c60190e64000fa9cec68a3198d002c8018083eaee2a345c70a005a0200406bd6bac45a7098d0184c8104037acea5388c6e2200b4040088d7e56dcd18a330a60613208401d7ef6e85a4e13130188b100407d5df35d0b49c2626038862c080bb9d7565d48b8d420313404088bf1bfeb5b2a270c4580670871043eaf537e2ea45c6a101c0b260407b9ef2a3a96a231c4c801e1b83203dccfdeda5388c6e2200d628c808fadbab31285c68802c80202835e8d9716a38544c802f090100b5feefab8546e151a2061262c808
private def guide5_0 : Nat := 0xaaa10c20220460a0008383021780a0280380e020817802008178020205e00802008185e178020060585e178000810c2aa88028038080020081d8020061d8760021800808e0100011c00100400040ec3b0ec004104080e038002800e020020080205e178020081785e008178061785e0002042aa8010002318090000101a1003080401000100cc33009010106604008021000845e1785e0002155402083185400830a801042a0042a0280a0bc00aaa0040418555002021550021500000
private def word5_1 : Nat := 0x1bdae991a28c60510000008fac65151a8c80640000003eb6225469980190000000f7474951aa600640000003dd1d2546a980190000000bf52e288b51902481000007ba971445a8c80640800003dd6c44a8d3300320400001eeb5c44a8d3300330008001afaca96169c20490200000f75711a634cc00c81000006f53ce234c69980496200000bbe2a5b0b55900c81000005fad66588b51900cc0020007d5b8514e27080640000023eb0b45469980190000000f7566229c50b00c80020007d6344a7142c0320000001eeb1a2538a160190004000ded8d129c50b01480000047d6d7094e28580640000023dd6b84a7142c0320400001f59592a34cc00c80000007bab5098d266006400100037b6344a7142c0320000011f588b31a4e100c80000005df56614eab080640000203dd6c2ca713840320400001f5b1945388c60190000008bf585c5116a320430200008bf531a88b4e100581000005f9d31a88b4e1005c0020005fac2e288b51900981000045fac6894e285802c0800002fd6c6894e285810c4010002fd6989b46270808c0800022fced85368c519021a0020046beda6368c51902181000045fa96a385231802c0800003ebee8d131a4630248b000006bee36368d45c01881000047d55d698da314640c21c000117ea538e149c200b0200000bf3a538e149c20431004000bf5a5a9116a320130200008bf5b214da3146408604400217eb0a6e149c200b0200000bf5b0a6e149c20431000080bf531385a4e100581000007d7dd0a66349c20491600000fad8cc5116a3200b1000008bf5b198a22d46408620001117eb0c4e1693840160400011f5f742e288b51902487000047bab88c2d26600640800003dd5b88c2d266006408010035f5c4616933005204000017eadc4616933004a0400801eead430b4a160190200000faeae530b49980380204000bf3ad430b4a1600d4004000d7d6a185a50b00c81000005f956a185a50b00690000407bab88c2d26600640800003dceb88c2d266006440002035f5c4616933005204000017e75c4616933004a2000101eead430b4a160190200000f7572985a4cc00c81000007d53ce530b49980195200000d7d6a185a50b01481000007d7dcd430b4a160291a00000d7d6a185a50b00c81000005fad6a185a50b00a88000407bab4642d27080640800002fd6989c2d27080640880002fd6989c2d27080940880003dd6a2e1693840320400001eea6270b49c20190200000faab8c4e169384032a400001afa6270b49c20290200000fafb8c4e16938405234000017e34a8e16933002a2008001afa5470b49980190200000fa9b8a8e1693300323400001eead190b49c20190200000f73ad190b49c20191000080bf3ad190b49c20291004000f7568c85a4e100c81000007b9d68c85a4e100c88000405fad68c85a4e101488000407d53cd190b49c20293200000f73ad186349c20191004000f7568c31a4e100c81000007d4bcd186349c20195200000bf5ad186349c20291004000bf5ad190b49c20191000080faa79a321693840326400001f56d190b49c20191000000bf56d190b49c200d0200400f7368c85a4e100c88000005fab68c85a4e100681002007d7370d85a4e100c81002007bb3ae230b49980293200000d7dad430b4a1600d0220000fad2a385a4cc00c88000007d6fcd430b4a160191a00000f76a6570b49980191004000f73ae230b499800b1004000f73b5c4616933001622001017e75c4616933004620080017e6ab88c2d266010c4200202fd6b50c2d285810c4010003dd7394c2d266006808100035e9dae530b49980493404000bf5ad430b4a160231004000fafbab50c2d28581a03810002fd6b50c2d285804c4010002fd556a185a50b02188200407bac6e230b499800b0240400d7f76b88c2d2660064d010002fc6951c2d266010c4010003dd6989c2d270802c40100035e75a6270b49c20493404000bf5a6270b49c20231004000fafba989c2d27081a03810002fd6951c2d266004c4010003ebeea5470b49980580e04000d79d6989c2d2708064d010003dceb4642d270802c4010003dc6d68c85a4e1005c0100407badad190b49c200b4020080d7a76b4642d27080a4d0100035ef5b5a321693840c23840101eeb5a30c693840162008001af4ed68c31a4e10249a020006bd3baa30c693840526808001f54ecb9a30c693840527218001ee56b4642d270802c80802035e9dad190b49c20193404000d7bd6d68c85a4e10288e100406bed68c85a4e100581100005fad6d190b49c20431004400defcdc361693840162008801bdaf571185a4cc00599100006bf2b6585c2d27081247011002fd4951c2d266002c0880003ebee8d430b4a160490e20000bf546995c2d266002dc0100037b9a37394c2d266002ce4900035f6c28b5118c03204000017ea5c28b5118c0260400801afb6168b5142c06204000117eb6b8516a231808c0802022fd5b8897122e004c0800022fceb8897122e004c4010002fd6b7112e245c01181200045fad6a12d450b00981000046beb8897122e00640800003eaee7112e245c00c8b000006beb7112e245c01881000047d7dcdc44b891700621c00011afb1165c4a320190200000bf5b1165c4a320131000080d7d91165c4a320310220000bf55622cb894640462080101afb0a65c4a320190200000bf590a65c4a320130200400d7daca85c4a320311000080faaba14cb894640328c00001f5f758532e251901c07000405fac88b2e251900981100006beb4617128c80640800003ebee88b2e251900c8b000006bed68c2e251901888020007d7dd622cb894640701c08001afb222cb8946403204000117eb644597128c804c4000222ef6d8516a23180640880002fd6970a2d446300981102006bec8532e251900c81000045fad90a65c4a320131000088f75ce225c48b80190200400bf176c44b891700166400001f5f757112e245c00c87002006bcdaca85c4a160311000088faaba42997128c80651800022fd6c88b2e251900988020046beb68c2e251900c81000047d7dd222cb894640321c0001177b5c28b5118c0320440001f5f7570a2d446300c87100006bed6d185c4a320311004008bbdb0b45a8a160191004000bf5d6168b5142c026204010177b5a84b5142c0320400801bd5744c971285802cc800003ebee91325c4a160190e00400d79d5aa4b5118c03240008057e2ad8992d446300999000046bed8d166250b00c82020006bed8e150a69c20310404008d7dae385429a70818410120235f6c2997128c806410100035f6c8532e251902882022006bed86270b49c20310404400faafa989c6522e00691810003ea7eb622d9894640710c10101afb4a8d9514640320808001f53f588b2e251900d23020007d7dd4a88b2e251900587e00005deda5a8cc4a320190420080fadfac6532a28c802c98800035fada5a8cc4a160311008088fadfad68c85a4e100ca3100017d4ad6c70a8534e100e61040445deda5390a69c20190404400f72ce94e4652b0802c9880003ea7eb226598942c0350c08801af7762ab6544e100c90042015fad7112e245c00581200005f95b1325a88c60231040080bf5b1165c4a320131004000d7dad185c4a320311004000fafbac4597128c80e03810003dd6d68c2e251900590100405fad6548ca51900988020006bfbb595232946403268080017e56b4617128c808c80802035ef5b5a30b89464062384010177d6970b8942c0260440001af46da5c2e250b00c9a020007d7578a723295840702c08001f5a52ba970b8942c03271180017eb642997128c804c4011003dc6b8516a23180644010002fcceae145a88c600e3204000d79b5c28b5118c0622008801f5575ae145a88c601c4604400bbdacc45a8a320190220000fafbac2d16a28580643880003ea6eb1325c4a160194620000fafba6b1325c4a160380e34000bf5ad988b514640262008801affad6cc45a8a320191c04400fafba531468a8580645880002fcf5d2b31468a85802ce190003ddeeb4a8e3294640701c08801afa735496a23180640901003eb7e36264b5118c01a4c808017e3aab192d446300999100005f9eb4e70a2d446300715320006beda6271948b80311008080fa9fad7118ca46301c43040405fadad185c4a320131004100fafcee29c8ca56101c0b040407d5dd0ead185c4a3201a1d84080bbdb8a723295840320840101f53f5a5391a2a1601a4604400fa9b96b1c2a34518c00f0dc0801bd7f6b4c45a8a3201a1620080fafd4ad0a8e3294640165988801f5fa95a6acc51a2a1601c1d84580fadf8c8532e251900593202006bedb0a65c4a320311008080fada546ca8a320380404000fabfac45b3128c806918100035f6d6ca85c4a320310420088f75b4a71c293840700808801f55f5b0b45a8a1601a4604400fab5ac2d350a85802d8880003ebee9ac2d350a8580e038b00035eee8556ca89c20192008420faa3ad6ca86349c200e6204808faa7a92d470a463005b1202007d6fc75a5a91328c601c464c400fafd5165a8cc4a320380e80808
private def guide5_1 : Nat := 0x546028a0e383181785e02081785e020c0bc2f0104102f0bc04102f0bc2f02f0bc2f01030bc2f0bc0bc0b0bc2f00302c2f0bc00084330a804103b0ec040ec3b03b0ec3b0030ec3b00304704711c0047047003b03b0ec03b0ec0ec3b03b0ec0041040bc2f02f01040bc2f0bc0bc2f0102f0bc2f02f0bc0bc2f0bc00c2f0bc00010403b0103b0ec0ec3b0ec00c3b0ec00c011c4700004711c000ec3b0ec03b0ec0ec3b0ec0ec3b0ec0041040bc2f02f0bc04102f0bc2f02f0bc2f0102f0bc2f02f0bc2f02f0bc2f0bc0bc030bc2f0002185402080020761d81d8761d8018761d8018008e000238002388e00760761d81d8760020800020761d8760761d8018761d800820805e05e02081785e1781785e0205e1785e05e1781785e1780185e17800020800201d81d8761d8018761d80180000000002388e238001d8761d81d8761d80082000020761d8760761d876076018761d800820800008205e1785e05e1785e0205e1785e05e1785e05e1785e178178061785e00042150000000007e1f81f87e000000000001f87e1f81f87e1f80000000000007e1f81f87e00008e00008e00002380761d801d81d8761d800066198198660000660661986600001981986601785e05e1785e05e1785e05e1785e00400000000001f81f87e1f80400004041f847e1f804000101004011d8761d804000198661981010119866045e1785e11785e17845e1785e00042a6318c000063180000000031800000000000030000330cc000000cc000000cc00000cc330cc02f0bc00bc0bc2f0bc0bc2f0bc0086100063186900004368400c261184018400124011986619810c230845e1785e11785e178005400318c200063080000808018400004040101010660404045e1780153080031854308400c2a184200a8610a00a8610a2f0bc002a10410631859008210020c2010410e40400840590105e005e00
private def word5_2 : Nat := 0x7d558dc28a700320000001f571145c2a300580000007d4b8a14da3003200000017e26c50a6d180510000400fac68a3194e00640000002fca330a6d180490000000fad8d146329c01880002007d538614ca700320000001f535c8536a100c80000005fac6518e2340320000001f5a6231368c00c80000007ba16942cab00320000001f531a46368c00680000007d598942ca700320000001ee35c4636a900c80000007d5c2d58995601600800003eb4b8a14da300700400001f5da16942cab00d04008001f5d4c4626d180198000000fae86a50b29c01c01000007d5c2d28595601600800003eb538614da300700400001eeafc2d28595600670800003eb598942ca700330000001f532a2a16d580580200000fad35c8536a101c01000007d5595931368c03808020007d61a8c4da300320000001f5a6231368c00c80000005fa328c4da840520000001eed2b2a165580190080000fad66231389901880002007d6b8542ca700320000001f5b5c2a165380380004000fadae150b29c00c80008007d632918ca700320000001f545c3136a100c80000007d646523194e00640004003dd0b4a165580190000000faa70989b4600640000003dce16942cab00328000001f5acc4a165380310000400fadae250b29c01c01000007ba546c2dab00320000001f545c3136a100c80000006f6564c4da300520000001f531a26c6d180190080000fab85a50b2ac00d01000007d757128594e00680800003eb1a28c65380190000000f7468a85b5600340000003eb1948c65380190000000fac2d285b5080340000003ea6b8a16d420190000000fad95946368c01c00020007bad2e285b5080700010003ea5a8a16d420190000000fad8d146368c01c01000007d696a285b5080700800003eb632918ca700700400001f5a5c4a171320380200000fad8ca46329c00ca0000007d6b31285c4c80e00800003eb6971285c4c81a08010003eb634518ca700700400001f5a5a8a171320380200000fad8d146329c00ca0000007b8d70a85c4e80e00800003dc6b8542e27407004000017e67d70a85c4e80670800002fc5d8542e2740328000001f5b2a28c6d180380200000fada5450b6a101c01000007d6c8d146368c01c01400007d6c689b1b4600e00800003eb695252da840700400001f5c5a9296d420194000000de97a344d8da30052c4000017e5919652daa40e020080017ec8cb296d520580200000bf35d19652daa4092c4000017ec4b9542daa40700500001f5b634518da3007008080017ec9196c2daa40540480001ee66a2d488b00c80000007d6b3516a445806400000237ba98d334a700320000011f54ec299a5380190020000bf56ec299a53801c0004008f728cb2a44580640000003dca32cc51160190000000fad51965488b00680100006bd988b522640320000001ee70a4e129c00c80000007d6c2d26615180340000023eacc499a5380190000000fab6624cd29c00c80000047d4b3126694e00644000003eb5b3126694e00700800023dd0b49985460190000000faa55931368c00688000006be169330a8c0320000001eea5c3536a100c80000007d6a2e1a9b50806400000237ba971334a8c0320000011ee4e989c25560190020000bf5d4b899a54601c0004008fad2e26695180640000003eaa971334a8c0320040001f54a325a91160191000000fad5192e288b00c88000007d6d5192d488b00e01100007b942d9522640320000001ee50b66289900c80000007d6a85b2a44c80340080003eb4c699a5380190000000faaa634cd29c00c80100007d528596a44c80644000003eb542cb8a2640322000001f5b542cb522640380440001ee85a3136a100c80000007d6a31b8894e01600800003eb5385c28a700700400001f5b5385c28a700380440001f528b8e1454600d1000000faa4e171529c00c88000005fb270b8a95580a440000037b4a4e171529c006b8000007d522e38895180644000003ea5171c28a8c0322000001f5b5171c28a8c0380440001f5a8b8e145460191000000f75a8b8e145460580220000fad45c7112a300c88000007baae8b8e225460199200000f75a8b8e145460380220000f7335171c28a8c032a400001f5ad545c70a2a3006f0100005fa970c4da840160000001f5a8b8626d4200b0000008bf686b4cd29c01180000046bd3a6270955808c0080002fc8b8e1454600b0000000fad45c70a2a300580100007d528c9a9b46002c4000002fcd464b89a300462000001f5b5464b89a3000e8040001f5aa16ca913200b0000400bf285b3114e002c0000003ea542d988a7001600400017eaa16cc45380230000400bf231b8514e002c0000003eb518dc28a700160040001f54a165a8d4200b1000000bf550b2e289901188000007d6d50b2d46a1003a0100006f6b8527094e002c0080003dd1a28b85460190000000f7468a2e15180640000003eb6345170a8c0320000801f5b1a28b854600d0000400f74a5a2e350806400000037ba328c75a8403200400017e55c28b855600d0020000d7c68a2e15180640000002fca345170a8c03200400017eb1a28b85460150000400f746522e15180640000003dd1948b85460190000000fad8ca45c2a300c80002007d6c6522e15180340001003dd1948b8d420190000000f746522e35080640000003eae329171a840322000001f571948b8d4200d1000000bf58ca45c2a300c80002005fac6522e35080540001002fc6329170a8c03220000017794b45d2ac02480000005f94a5a2e95601240080002fcac2d170a9402a0040001ee8535192ac00c80000007bab4517222c0320000001eeb296a3255800b1000000fad71145c88b00688000005de345175a300320000001f5acc45d2a300c80000007d556622e951806400800037bab31175a8403200008017ebab31175a840380008801bdc5a88bad420190000400bf32d445d8a902488000006f6e2d445d6a100e01002007b9330c69a840320000001f5a998634d420190020000fab4cc31a6a100c88000007d6d4cc31a6a100e01100005fb56622eb5080640001003dd1948b85460190000000f768ca45c2a300c80100007bb468a2e15180640001003dda345170a8c0322000001ee8ca45c6a100c80000007bac68a2e15180680800002fce345170a8c0170000001f5b6345170a8c0340400801f551c46168a8c00f0000801eeb1948b8d4201a0200000fadb1948b8d4201a0220000fa9b1948b8d420078020000bf58d145c2a300590000007d6a8d145c2a300590100007d544e985a2a300390002007d6c6522e151802c4000002fd6329170a8c0862000001f5b6329170a8c0340400801f5b1948b8d4200b1000000bf58ca45c6a102188000007bab8522e454802c4000002fd538ca45c6a1005b8000007d558ca45c2a300590002005f958ca45c6a102190002005fa97122e445804c40000035e8d8ca45c2a300c9a000007d7eb1948b85460580e00000faa25c48b91160072000400fad4cc85a2a30058800000616f53ee722d4a1501100007d5d4cc85a2a3003c0100007b9429a8c956002c4000002fd5386169a300862000001f565a90b4d4200b1000000bf1ca52d464ab0016e000001af7ad68c2d34601247000002fd5386169a300262000001f5b5386169a3000e4040001af3aa6642d15180647000003eb5332168a8c0162000001f575332168a8c0170040001f5b5332168a8c0340400801f5b6a6642d15180380c01003eb4b5296a22c0162000001f574b52169a840322000201f5a9990b4d4200b1000000fa9a9990b4d4200b8020000fada9990b4d4201a0220000bf54d332169a84016e0000017e4ed4cc85a6a10219c100007d554cc85a2a300590002005fb26642d151802c4000002fdbc6522e151802c4080002fdbd8ca45c2a300588101006f516aa2e445802c4000003eb6189c2d350801c4001002fd9332169a840162000001f5b142e169a8400e2040001f5b194a325460380200000f758ca45c6a100e01000005deca518eb5080640800003dd4d89175a300b00400001f5b252cc69a840700440001f5b5386169a300380440001eeb0a6a32d180192000000bf131345c6a100690000007d6c8ca5192a300690100006f7468a8e95180644000003dce345171a3401a2000001bdd19463ad420191000000fad4e185a68c00c88000007d5a70c2d34600644000003ea5e8ca31d6a100ca9000005faa69c30b4d1800d7000000bf28d151d2a300c88000005f9468a2e34680544000002fc8b51175a8402a2000001772ac68a8e9518064e000003dd614d464ab00162000001ee56168b91520191000000fabb296a3255801a0220000fada9990b4d4201c0220000f7294b5192ac00c88000007d6a6642d35080644000003ead332169a840322000001ee29ca5a8c95600654800002fd534cc85a6a1006b8000007bb58535192ac00590100006bd189a2e454806440000035e538535192ac00c99000007d6d2d485a6a100690100007d6b2a28c95180644000003eb6a6642d35080700880003eb5332169a840322000001f569990b4d420191000000bf54d332169a8401ae000001eeb5330c69a840b00440001f56a98634d420191000000f757d530c69a840332400001eeb5330c69a840700440001f5a554cc31a6a1006f0100007d554cc85a6a100690100005f932a28c951806440000035e556545192a300c9c000007bb429a8cb4600644000002fd8c4d171a8401a2000001f5b2329464a8c01a2040001f5b194a325460191000000bf68ca45c6a100688000006f597122eb4600344000003dd7e8ca5192a301c0d000007d7c8cd31a6a100c88100007d59b122eb46006440000037aae94b31a6a100599000007d5d4e185a68c00688100005fb58ca31d6a100d08020007d5d4e185a68c00d08020005dd176328c75a84035a008001f5b6329464a8c01620800017eb6329171a840862080001f564ba9171a8400e20800017e5ad8ca5192a30059c200007d4d4cc85a6a1005c0100007d6d4cc85a6a100d01100005f93b5332169a840867040001bdb9530c69a8403404400017ec9e54c31a6a1021d8100007d6955330c69a84017c040001afa57d5330c69a84093c070001f529951464a8c0164040001f5b0c4e169a8400e2040001f5a4d8e169a3001620400017eab494b31a6a1005d8100006f53b5386169a3001670400017e4758a52cc69a84017a0e0001eeb194a3254601a0200000f7585331a68c00d01000005deca518eb5080680800003dd6c29171a840340400001f5b614d465a300164000801f5b598946622c00e4000801f5b6345170a8c0164040001f5b614cc69a3000e4040001f5a6c68a2e151801d0101003dd614d464ab001620000017e5616ab254a0131000000f73b296a3255800b4020000fada9990b45460071080000f7294b5192ac00588000007d5d2a18d350802c4000002fcd384c69a300462000001afcaca5a8c95600a4d0000035ef58d131a68c0148e000007bb58535192ac00590100007d6da5431a6a100390100005f932a28c951804c40000035e558535192ac00c9a000006bd6b0a6a325580191c00000bf5a9c2634d180232020000fae4eca5a8c95600c86880003eb6a6642d15180680801003ea5332168a8c01620000017ea8a6642d151802dc000003eb6a6618d35080680880003ead530c69a8401620000017e29aa618d350802dc000003eb4d6545192a300701202007d4d6545192a300590002005f8ab5951464a8c0267000801f5b5950c6a22c01640400017ec6d65431a88b0099c100007d4aa998634d420074040400fad9194a3254600b1000400fad90a6634d420071000400ded31385a68c00588000007bafd194a325460381600000f71d614cc69a300382c000017efa329171a8401620400017ed5330c69a840162020001bdaa166b4d4200b1000000f75fa52cc69a840702c00001ee7ad8522e35080705800002ef2968ca5380190000000bf594b45c6a100980002007d55b0b45c6a100380202005fa989a2e350804c4000003ea6989a2e350801c80010035f5988d6d420190000000bf594b45c6a100988000007d6ab0b45c6a100388200005dfd70a2eb4600640001002fd497122e445804c0081003eb65651b0a8c03220000017e34c6918da3002620400017ed656518da3002620008017e2ca91945460131000000bf52ca919454601a0220000f75ad9513a4a8c01c20080217eaa165c51320131000000bf5aa170b4d420160220000bf531385a6a100988000006bf2b6168b8d420191c00000fad48c71a253800b2020000bf550b2e289900988000006bd6aa165c51320193400000fad4a165c513200b1040000bf2d628597144c804ce080003eb59513a4a8c03220000017e75c29384a700262040001bdad9893a4a700262000011ee2eb3146894e0068c800003eb4b6624e929c00388200045ddeb598a344a700323840001afa6169330a8c032084000177a8b91a25460191000000bf236169330a8c01c64000017ea4c6918da300262040001af2d9a9330a8c0322000021af46b352661518064d000003eb6c65388951801c4100003ead266388951802c8080002fcf54998e225460133820000fa948b8e2254600b2020000bf32aa2e388951804dc0800035f595aa2e388951806780e00035faa66388951806440200035f5231b8894e00641080002eeb5a8c6e225380191c20000d7948b8e225460192020000
private def guide5_2 : Nat := 0x11780463010bc0bc2f00340340bc2f0bc0600205e178042f0bc0bc2f02f0bc2f00c2f00402c2f0bc000400bc063181781785e03181781785e05e17805e1781785e05e1785e0302f02f0bc0bc2f00bc2f02f0bc0bc2f0bc02f0bc0bc2f02f0bc2f02f0bc2f00c2f0bc02c2f0bc02c2f0bc000041fc7f008c6021781785e05e17805e0681781a05e1785e030010040bc2f0040bc2f0bc021785e05e1781785e1781785e17806178020080585e178020161785e178000998123d0f403d0f4003b0ec0ec3b00ec3b03b0ec3b03b0ec3b000111003d0f403b0ec0ec3b00ec3b0ec0ec3b0ec00c43100c43100c4310310c43100c4310c40c4310c431002f0bc0bc2f0bc0bc2f0bc02f0bc2f02f0bc2f0bc02f0bc0bc2f0bc0bc2f0bc02f0bc2f02f0bc2f0bc0bc2f0bc2f0003d00f43d000ec3b00ec3b03b0ec3b00003d03d0f4003b00ec3b03b0ec00c40310c40310310310c40310c4310310c40c4310c400bc2f02f0bc2f00bc2f0bc0bc2f02f0bc2f00bc2f02f02f0bc02f0bc2f02f0bc0bc2f0bc000f400f4003b0ec03b0ec0ec3b0ec011b003d003d000ec3b00ec3b03b0ec3b000c400c40310c40c4310310c43100c4310c40c4310c40c4310c431002f0bc0bc2f0bc02f0bc2f02f0bc2f02f0bc2f0bc02f0bc0bc2f02f0bc2f00bc2f0bc0bc2f0bc0bc2f0bc2f000000f400003b00ec3b03b0ec3b03b0ec3b00010f0000f40003b00ec3b03b0ec0ec3b00000c40310c40c40c43100c4310c40c4310310c431002f0bc0bc2f0bc0bc2f0bc02f0bc2f02f0bc0bc2f0bc02f0bc0bc0bc2f02f0bc02f0bc2f02f0bc0bc2f0bc0bc2f0bc007f1fc1fc7f1fc07f07f1fc1fc7f00ec3b03b0ec3b03b0ec3b007f1fc1fc7f00bb07f1fc7f02ec07f07f1fc03b0ec0ec3b0ec0ec3b0ec01fc7f07f1fc7f00c4310310c40c4310c40310c4310310c4310310c4310c400bc2f02f0bc2f02f0bc2f00bc2f0bc0bc2f0bc0bc2f0bc2f00bc2f02f0bc0bc2f0bc0bc2f0bc02f0bc2f02f0bc2f02f0bc2f0bc0bc2f0bc2f00020d000a500d000a50000000340c4310281785e1781785e17805e1781785e05e17805e1781785e05e17805e0681a05e1781a05e1785e001a1008780021e01d8760761d81d87600021e00008780761d81d8761d81d8761d80008780008780000620188620621886206218862005e1781785e05e17805e1781785e1781785e17805e05e1781785e05e17805e1781785e1781785e1781785e178013f81a0fe3f814a111a0fe3f8fe040684fe3f81422f0bc0bc2f0bc0bc2f0bc08bc2f08bc2f08bc2f022f0340d08bc2f03422f0bc2f000308101000000000f40ec3b0ec00000000003d03b0ec00000000003b0ec3b03b0ec0ec3b0ec0000000003b0ec0ec0ec3b000c40bc2f0bc02f0bc2f02f0bc0bc2f0bc02f0bc0bc0bc2f00bc2f0bc0bc2f02f0bc2f0008000020761d800040000103b0ec004000000000ec3b03b0ec0ec3b0ec00040bc2f0085e1781785e05e1785e00080205e0081785e178000879e00152000000761d8760761d81d8761d80000548000001d8760760761d81d87601a318188681785e17869a05e1781781785e1a05e1785e05e1781785e1781785e1780199980900000006a81a267800000000006a86899e000000001e87a07a1e87a0000000000000760761d81d876001921ea6298601f206486298600621881886218805e1785e05e1785e05e1785e0000000006a81a26780005a80005a800001a25a8000000001e87a007a1e800001660598166000001660761d8760761d8760012e13212e04b92e04b92e04b92e00621881321886201785e1781785e1785e05e1785e178004000000067800000000019e00000000007a007a01e87a000000000000001d8760001860001860062006201886201785e05e1785e05e1785e004d2348034803480006780a90004040116611d87601348d20348d2040621018811785e17845e1785e00101a006800019e01e0000000000001e8069a68001a00068000007601a69a0000680001a05e1781785e1781785e1781785e178019810960836800780001a000c09c20001860585e1780205e1785e0002021318c61a0c20024630001b40000000603081860918461006100c3000030c0610c400c40bc2f0bc0080231809308004068400c201030c0243084618100211785e000215e5e5e00
private def word5_3 : Nat := 0x3ead432965a80680000000f7446a3196a01600000003eae148c65a80580000000fab54a3196a016000000035e547622cb500a22000001f589950b2d401c00000007d626518cb500d00000001afb5c28b86260611000000d7a9594632d401880100006bec4ca3196a00c44000003eb542a165a80380000000fa994a52b2d401888000007d626542cb500700000001ee46368c31502c00000006bd270b46189814440000035e946622cb500a22000001af56331165a80311000000d7a56188b2d402888000007d7ea9c2d186260580e00000d7d56188b2d401888000007b93cec35185aa0380e00000bba94b5296a01240000002ef352d4a5a80290000000bf646368c31502480000045dcab1b4618a81244000002ee698da30c540522000001779596a52d400c80000005de1ad434b5005200000017746368d2d402480000005dcd31b4696a00a440000035f0d6e145a80190000000dedb1968d2d400590000005dca31c4696a00a44000002ee53a6388d2d40148e000005ddc2eb8516a006440000037bd396264c4c0162000001bd6b570c46989802ce0000035f0b4a165a80190000000d7b3128596a00640000002ef156a1a5a80490000000d7a31b8516a01240000003eb61adc28b500320040001af3156e145a80191000000bf331266189802c0000002fccc4a165a800b0000000
private def guide5_3 : Nat := 0x11450bc02f00bc0bc2f0bc001401405001c0140140501402f01c0bc2f01c0bc2f0bc0014070202b3c2f02f0bc2f058178042f02f0bc1600205e178042f0bc0bc2f02f0bc2f03c2f0040bc2f0bc0004043b0100cecec008c26b800219665800866019819819866198010bc0bc0bc2f0bc0010040bc0102f0bc2f000107f07f1fc07f07f07f1fc0d332c1fc1fc7f003703707f0dc3700dc370370dc0dc370dc000cc0cc330cc0ab0cc0cc330cc0cc330330cc33002f0bc0bc2f02f0bc2f00bc2f02f0bc2f02f0bc0bc2f0bc02f0bc0bc2f0bc0bc2f02f0bc2f0047012cc384b52cc0b70b30b72cc2dcb52cc00dc0e4370dc00e4370bb0e4370dc00d42cc0cc3300cc0cc330cc00d4350330cc0cc330cc00bc2f0bc0bc2f02f0bc2f00bc2f0bc0bc2f0bc2f00bc2f0bc2f02f0bc2f02f0bc2f0bc0035c0cb0cb32ccb003700dc0dc0e4370dc00cc033032c0cc0cc33002f02f0bc2f00bc0bc0bc2f0bc02f0bc2f02f0bc0bc2f0bc008d08d2348d02348d08d2348d0037039234370234370dc08d0dc32c390dc37008d0330cc08d08d0330cc3302cc8d0330cc0cc330cc00bc2f02f0bc2f00bc2f0bc0bc2f0bc0bc2f0bc2f00bc2f0bc0bc2f0bc0bc2f0bc2f0015541ec32c555055507b0dc371554015542bc0540af00d40cc5402f0bc2f02f0bc540bc2f0bc0bc2f02f0bc2f00bc2f0bc0bc2f0bc0bc2f02f0bc2f0047001011a3681ae0d1a1b81b806e0d06d00d4000330cc1a05e1781785e17805e1785e05e1781785e17805e1781781785e01785e1781785e05e1785e0015ac0400d40000330580081785e010bc2f02f0bc0bc2f0bc0010040bc0102f0bc2f00010ececec00842083838aaa01ae0001ae019619619665801ae001ae019619665803486e06619866034862188188620621886201785e1781785e05e1785e000286800e196658028a348d203480348065865996658069a00e0380028681780e05e1780e05e1785e000a16080658019966580181a01a06581961966580700c4042c2f0bc2f0030bc2f00070200808085e5e020217978085e065e5e00
private def word5_4 : Nat := 0x0
private def guide5_4 : Nat := 0x23155a2a03e01181181785e17800884614046041f00c0100b0bc2f00010e1825e0a0a038381085e02021780810bc0404041979780806165e5e00
private def word5_5 : Nat := 0x6a0d8d9b2c64292000000170959665b0b08c80000006a0d8d9b2c64232000000185a2325c10169580200000c2d82325c10869700220000fad6212c485849c01000007d75ec425890b0919c200000f82b0b2e566c08c88000007bad0632c47084ac01100007d6b8416240ca4644000003e08e70d2eca630a4990000051ad60c2e011949c01100007c0c7312e586b08c90002006e0ad6325cacd81193200000c29a198606cc09701004000d459632088c4652e020401002eb5980b1042d2700440001f577505c3038c848ce1100000d6d6c886301c29380240400fad7a585830362148ce1104005e0fc8ccd9963a4262644000177fad3833088e161286e0c80002faf52588cc02329315220800175b598042e3052702010101f5a5d85c1016e0290be040400
private def guide5_5 : Nat := 0x2a04086150861011c00040ec3b00200a00e0205e0080205e0080185e178000810a88c6020001a000c0010330cc0200019800200800081785e1780008542083184020c201042004202020bc00a8040418540080854008500000
private def word5_6 : Nat := 0x170c6c8cd7610a480000007c19b2336c64292000000170ccd919a6c61610000400f8394d6642e85240000003e0dca6b321742920000801f08e966535c08c80000007c23a5994d702520000001ee0cc66030348c80000000b8331980c0d25200000017035c665b0b08c80000006be02d980b112520000001f036366c8cd08c80000007c252d994bb02320000001f58cd66030348c80000007c0d8d9b23342320000001a84ec34b86561198000000f822e5a5c94b0a4a0000007bac6083198c24648000002fd4331980c0d29220000002eac190b06069611000000f812eca6370d0a888000006e0d6633299584644000002fd602d980b1125220000003575832160c0d292804000185b5c20b90169491000000bf562105c8c849488000007d73ac420b91909683200000bf58c106370848c88000005fad0cc8583034a490100000bb46403190e24644000003e0bb86d2e1b185244080003e04b9697252c2922000001a84ec34b86561191000000fae5dd86970cac2712400001af0cc66030348c80000000ba866330181a4c40001003eb016c886309380000000d7d80b64431849880100007c0d8d9b23342320000001af3446c886309311000000d7c64322111a4640000002ef632191088d2320040001b8d19acd86c61190000400f8136366c8cd08c80002005de870b2218c24644000003e12b2cd85ca1190000000d4294b66cae108c80100006e1cacb32976046400010035f602d910c6126220000002e7602d910c612a2804000146ac420b919093110000001a9d438610dc212710c00001afd1900b86069191000000c2dd1900c64389380200400fadb983210cc61270060080177b1900c6e029191000000d7ea1990b0e0295110200001750cc30366049888000005fa88c9624a424644000002fd6c0c981b3024a44100002fd4384c0dd212322000001afac425890b093110000001abf8384c0dd212706400001f056325cb0d61191000000f82529663acd811940200001ad06331860c48c88000007d4b30162405a4e04000002fd4b0e1318644486b8000006e2aacc32b76108c88100005deb8416240ca46440000037b97b0b2ec95909c19000007c0a70d2ec95908ca0100007c0aae131d66c08c90100007c1398972c35846440000037056b192e586b08c9c000006bec8190cc3034b088200005fad60c8c131849190100000d7eb202dc04b812e02c40001afb1c2230488d2622040001f5bf47088c122349c43100005f8d6600cc30348988100007c3228b961add30216e040001a85f42a98e3a4d7029259c0001f5b591232088d232404000146a1c2438e109311000000d7d9190446e029311020000f757082238c149c08000005fab22165c0c8890b7000000bbdb2160c0d8852622080801b829994d723a423240400017e66c858303621489b8100007c126cd85cb2b21194040400
private def guide5_6 : Nat := 0x2210cc23011c03b0ec03b0ec0ec3b002f01040bc2f0102f0bc0bc2f0bc00c2f0bc00086118002388e01d8760761d800081d8760061d8760002081785e0205e1781785e1780185e178001084001f87e07e1f8000007e07e00238008e00760761d80066066198006606601785e05e1781785e000001f81f87e0000007e07e1f800000000761d8760001986600006619805e1781785e1781785e178001098c600031800000c000cc00033000330cc00bc0bc2f02f0bc0063186800da000c06100120066198660308c205e1785e05e1785e001318c0063000000180000000006600005e1780100c61308003098400218420086108bc2f00098c6160820020c04104380008058005e005e00
private def word5_7 : Nat := 0x17e665b0b2ec09c00000005f933658597284e040000030ac421986309380000000fad8cca597605600000003ea216cc05889580000000bbb3646718e84e000000030b4380c65d09580000000c2b0603197424e00000003eac430b06069380000000bf166594b2ec0ac08000005f9ea6c2cb942700000001f58197082c449c00000005fa176c2cbb027000000014606c70d2e049c00000005f8b3658597284e040000028c0b8e1a5c09580000000bbcd4b8717284e00000003dca6a6c2cb942d04000001f552b36165d81382000000c29a1c10b2e04ac08000006e133658597285244000002fc59b2c2cb942702000001eec8b3658597285a2c00000370a1bac2cb9423220000017e2cd96165ca1381000000f816a6a6c2cb94292e00000185a0c7612e849c0000000614531884ba12700000001afa5c70e2e509c0000000518171834b812700000001af34b8e1c5ca1381000000a3086b1097424e000000030a0c6c186309380000000a3e05c60d2e049c00100000ba88cb3016224e04000003eb616ec25d813800000001a885b3016224e00000002fd4c6e1a5d813800000001a831b8416224e00000003eb418e025c09380000000f833658c97284640000002ee99b2c64b942702000001f086bb192e508c80000005f9435d8c97284e04000003ea0c6e105889580000000f8439b8697604640000003eaa566c2cbb02702000001774cd96325ca1381000000bf6299b2c64b942716000001ee4e996325ca1381000000
private def guide5_7 : Nat := 0x266043d00ec03b0ec00c40310310c431002f02f0bc2f00bc0bc2f00bc2f02f0bc2f0007f1fc07f07f00ec3b03b0ec00c40c43100c4310310c431002f0bc0bc2f0bc02f02f0bc0bc2f00bc2f02f0bc2f02f0bc2f0000d10f00ec0ec3b010f00c40310310c400bc0bc2f00bc0bc0bc02f0bc0bc2f02f0bc00a507f1fc00d07f1fc0a05e1781785e01781785e05e17801a0681785e0681785e17800181003b001003b03b0ec0085e05e17800205e178000866660216a001a25a800007a1e80598598000761d81d876012e4b84b92e04c86218805e1785e05e1785e000019e0001e81e87a000000760061806206218805e1781785e000d2019e02a00001660761d80348d20062006201785e05e1785e001e00001e80068068001d8001a00681785e05e1781785e0066002021a918c0000189061030c00c3003102f0bc0023180800680030c3008c2061800205e17800085e5e5e00
private def word5_8 : Nat := 0x0
private def guide5_8 : Nat := 0x8c4370033002f00bc0bc2f0bc00470056042f00040bc2f00010ecec0114532c03401c0bc2f000501c085e020217808065e5e00

private theorem shape5 : profileOK (outerLines 5) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame5 : frameOK (outerLines 5) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry5 : rules5.all (fun rs => rs.all (ruleOK (outerLines 5))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq5 : walk rules5 6 (root (outerLines 5)) = jobs5 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_0 : verifyJob rules5 jobs5[0]! guide5_0 word5_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_1 : verifyJob rules5 jobs5[1]! guide5_1 word5_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_2 : verifyJob rules5 jobs5[2]! guide5_2 word5_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_3 : verifyJob rules5 jobs5[3]! guide5_3 word5_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_4 : verifyJob rules5 jobs5[4]! guide5_4 word5_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_5 : verifyJob rules5 jobs5[5]! guide5_5 word5_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_6 : verifyJob rules5 jobs5[6]! guide5_6 word5_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_7 : verifyJob rules5 jobs5[7]! guide5_7 word5_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok5_8 : verifyJob rules5 jobs5[8]! guide5_8 word5_8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified5 : ∀ s ∈ jobs5, ∃ g w, verifyJob rules5 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 9 at hj
  interval_cases j
  · exact ⟨guide5_0, word5_0, ok5_0⟩
  · exact ⟨guide5_1, word5_1, ok5_1⟩
  · exact ⟨guide5_2, word5_2, ok5_2⟩
  · exact ⟨guide5_3, word5_3, ok5_3⟩
  · exact ⟨guide5_4, word5_4, ok5_4⟩
  · exact ⟨guide5_5, word5_5, ok5_5⟩
  · exact ⟨guide5_6, word5_6, ok5_6⟩
  · exact ⟨guide5_7, word5_7, ok5_7⟩
  · exact ⟨guide5_8, word5_8, ok5_8⟩

private theorem prove5 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 5) f) → ∃ colors, checkColors (blocks (outerLines 5) f) colors = true :=
  verified_profile shape5 frame5 symmetry5 jobEq5 verified5 f

private def r6_1 : Rule := ⟨0xab9876543210, [0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 12, 11, 14, 13, 15]⟩
private def r6_2 : Rule := ⟨0xb9a876543210, [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 13, 15, 14]⟩
private def r6_3 : Rule := ⟨0x9ba876543210, [0, 2, 3, 1, 5, 6, 4, 8, 9, 7, 11, 12, 10, 15, 13, 14]⟩
private def r6_4 : Rule := ⟨0xa9b876543210, [0, 3, 1, 2, 6, 4, 5, 9, 7, 8, 12, 10, 11, 14, 15, 13]⟩
private def r6_5 : Rule := ⟨0x9ab876543210, [0, 3, 2, 1, 6, 5, 4, 9, 8, 7, 12, 11, 10, 15, 14, 13]⟩
private def r6_6 : Rule := ⟨0xba9786543210, [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 7, 8, 9, 13, 14, 15]⟩
private def r6_7 : Rule := ⟨0xab9786543210, [0, 1, 3, 2, 4, 6, 5, 10, 12, 11, 7, 9, 8, 14, 13, 15]⟩
private def r6_8 : Rule := ⟨0xb9a786543210, [0, 2, 1, 3, 5, 4, 6, 11, 10, 12, 8, 7, 9, 13, 15, 14]⟩
private def r6_9 : Rule := ⟨0x9ba786543210, [0, 2, 3, 1, 5, 6, 4, 11, 12, 10, 8, 9, 7, 15, 13, 14]⟩
private def r6_10 : Rule := ⟨0xa9b786543210, [0, 3, 1, 2, 6, 4, 5, 12, 10, 11, 9, 7, 8, 14, 15, 13]⟩
private def r6_11 : Rule := ⟨0x9ab786543210, [0, 3, 2, 1, 6, 5, 4, 12, 11, 10, 9, 8, 7, 15, 14, 13]⟩
private def r6_12 : Rule := ⟨0xba9867543210, [0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12, 13, 14, 15]⟩
private def r6_13 : Rule := ⟨0xab9867543210, [0, 1, 3, 2, 7, 9, 8, 4, 6, 5, 10, 12, 11, 14, 13, 15]⟩
private def r6_14 : Rule := ⟨0xb9a867543210, [0, 2, 1, 3, 8, 7, 9, 5, 4, 6, 11, 10, 12, 13, 15, 14]⟩
private def r6_15 : Rule := ⟨0x9ba867543210, [0, 2, 3, 1, 8, 9, 7, 5, 6, 4, 11, 12, 10, 15, 13, 14]⟩
private def r6_16 : Rule := ⟨0xa9b867543210, [0, 3, 1, 2, 9, 7, 8, 6, 4, 5, 12, 10, 11, 14, 15, 13]⟩
private def r6_17 : Rule := ⟨0x9ab867543210, [0, 3, 2, 1, 9, 8, 7, 6, 5, 4, 12, 11, 10, 15, 14, 13]⟩
private def r6_18 : Rule := ⟨0xba9687543210, [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 4, 5, 6, 13, 14, 15]⟩
private def r6_19 : Rule := ⟨0xab9687543210, [0, 1, 3, 2, 7, 9, 8, 10, 12, 11, 4, 6, 5, 14, 13, 15]⟩
private def r6_20 : Rule := ⟨0xb9a687543210, [0, 2, 1, 3, 8, 7, 9, 11, 10, 12, 5, 4, 6, 13, 15, 14]⟩
private def r6_21 : Rule := ⟨0x9ba687543210, [0, 2, 3, 1, 8, 9, 7, 11, 12, 10, 5, 6, 4, 15, 13, 14]⟩
private def r6_22 : Rule := ⟨0xa9b687543210, [0, 3, 1, 2, 9, 7, 8, 12, 10, 11, 6, 4, 5, 14, 15, 13]⟩
private def r6_23 : Rule := ⟨0x9ab687543210, [0, 3, 2, 1, 9, 8, 7, 12, 11, 10, 6, 5, 4, 15, 14, 13]⟩
private def r6_24 : Rule := ⟨0xba9768543210, [0, 1, 2, 3, 10, 11, 12, 4, 5, 6, 7, 8, 9, 13, 14, 15]⟩
private def r6_25 : Rule := ⟨0xab9768543210, [0, 1, 3, 2, 10, 12, 11, 4, 6, 5, 7, 9, 8, 14, 13, 15]⟩
private def r6_26 : Rule := ⟨0xb9a768543210, [0, 2, 1, 3, 11, 10, 12, 5, 4, 6, 8, 7, 9, 13, 15, 14]⟩
private def r6_27 : Rule := ⟨0x9ba768543210, [0, 2, 3, 1, 11, 12, 10, 5, 6, 4, 8, 9, 7, 15, 13, 14]⟩
private def r6_28 : Rule := ⟨0xa9b768543210, [0, 3, 1, 2, 12, 10, 11, 6, 4, 5, 9, 7, 8, 14, 15, 13]⟩
private def r6_29 : Rule := ⟨0x9ab768543210, [0, 3, 2, 1, 12, 11, 10, 6, 5, 4, 9, 8, 7, 15, 14, 13]⟩
private def r6_30 : Rule := ⟨0xba9678543210, [0, 1, 2, 3, 10, 11, 12, 7, 8, 9, 4, 5, 6, 13, 14, 15]⟩
private def r6_31 : Rule := ⟨0xab9678543210, [0, 1, 3, 2, 10, 12, 11, 7, 9, 8, 4, 6, 5, 14, 13, 15]⟩
private def r6_32 : Rule := ⟨0xb9a678543210, [0, 2, 1, 3, 11, 10, 12, 8, 7, 9, 5, 4, 6, 13, 15, 14]⟩
private def r6_33 : Rule := ⟨0x9ba678543210, [0, 2, 3, 1, 11, 12, 10, 8, 9, 7, 5, 6, 4, 15, 13, 14]⟩
private def r6_34 : Rule := ⟨0xa9b678543210, [0, 3, 1, 2, 12, 10, 11, 9, 7, 8, 6, 4, 5, 14, 15, 13]⟩
private def r6_35 : Rule := ⟨0x9ab678543210, [0, 3, 2, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 15, 14, 13]⟩
private def r6_36 : Rule := ⟨0xba9875643210, [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩
private def r6_37 : Rule := ⟨0xab9875643210, [0, 4, 6, 5, 1, 3, 2, 7, 9, 8, 10, 12, 11, 14, 13, 15]⟩
private def r6_38 : Rule := ⟨0xb9a875643210, [0, 5, 4, 6, 2, 1, 3, 8, 7, 9, 11, 10, 12, 13, 15, 14]⟩
private def r6_39 : Rule := ⟨0x9ba875643210, [0, 5, 6, 4, 2, 3, 1, 8, 9, 7, 11, 12, 10, 15, 13, 14]⟩
private def r6_40 : Rule := ⟨0xa9b875643210, [0, 6, 4, 5, 3, 1, 2, 9, 7, 8, 12, 10, 11, 14, 15, 13]⟩
private def r6_41 : Rule := ⟨0x9ab875643210, [0, 6, 5, 4, 3, 2, 1, 9, 8, 7, 12, 11, 10, 15, 14, 13]⟩
private def r6_42 : Rule := ⟨0xba9785643210, [0, 4, 5, 6, 1, 2, 3, 10, 11, 12, 7, 8, 9, 13, 14, 15]⟩
private def r6_43 : Rule := ⟨0xab9785643210, [0, 4, 6, 5, 1, 3, 2, 10, 12, 11, 7, 9, 8, 14, 13, 15]⟩
private def r6_44 : Rule := ⟨0xb9a785643210, [0, 5, 4, 6, 2, 1, 3, 11, 10, 12, 8, 7, 9, 13, 15, 14]⟩
private def r6_45 : Rule := ⟨0x9ba785643210, [0, 5, 6, 4, 2, 3, 1, 11, 12, 10, 8, 9, 7, 15, 13, 14]⟩
private def r6_46 : Rule := ⟨0xa9b785643210, [0, 6, 4, 5, 3, 1, 2, 12, 10, 11, 9, 7, 8, 14, 15, 13]⟩
private def r6_47 : Rule := ⟨0x9ab785643210, [0, 6, 5, 4, 3, 2, 1, 12, 11, 10, 9, 8, 7, 15, 14, 13]⟩
private def r6_48 : Rule := ⟨0xba9857643210, [0, 4, 5, 6, 7, 8, 9, 1, 2, 3, 10, 11, 12, 13, 14, 15]⟩
private def r6_49 : Rule := ⟨0xab9857643210, [0, 4, 6, 5, 7, 9, 8, 1, 3, 2, 10, 12, 11, 14, 13, 15]⟩
private def r6_50 : Rule := ⟨0xb9a857643210, [0, 5, 4, 6, 8, 7, 9, 2, 1, 3, 11, 10, 12, 13, 15, 14]⟩
private def r6_51 : Rule := ⟨0x9ba857643210, [0, 5, 6, 4, 8, 9, 7, 2, 3, 1, 11, 12, 10, 15, 13, 14]⟩
private def r6_52 : Rule := ⟨0xa9b857643210, [0, 6, 4, 5, 9, 7, 8, 3, 1, 2, 12, 10, 11, 14, 15, 13]⟩
private def r6_53 : Rule := ⟨0x9ab857643210, [0, 6, 5, 4, 9, 8, 7, 3, 2, 1, 12, 11, 10, 15, 14, 13]⟩
private def r6_54 : Rule := ⟨0xba9587643210, [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 13, 14, 15]⟩
private def r6_55 : Rule := ⟨0xab9587643210, [0, 4, 6, 5, 7, 9, 8, 10, 12, 11, 1, 3, 2, 14, 13, 15]⟩
private def r6_56 : Rule := ⟨0xb9a587643210, [0, 5, 4, 6, 8, 7, 9, 11, 10, 12, 2, 1, 3, 13, 15, 14]⟩
private def r6_57 : Rule := ⟨0x9ba587643210, [0, 5, 6, 4, 8, 9, 7, 11, 12, 10, 2, 3, 1, 15, 13, 14]⟩
private def r6_58 : Rule := ⟨0xa9b587643210, [0, 6, 4, 5, 9, 7, 8, 12, 10, 11, 3, 1, 2, 14, 15, 13]⟩
private def r6_59 : Rule := ⟨0x9ab587643210, [0, 6, 5, 4, 9, 8, 7, 12, 11, 10, 3, 2, 1, 15, 14, 13]⟩
private def r6_60 : Rule := ⟨0xba9758643210, [0, 4, 5, 6, 10, 11, 12, 1, 2, 3, 7, 8, 9, 13, 14, 15]⟩
private def r6_61 : Rule := ⟨0xab9758643210, [0, 4, 6, 5, 10, 12, 11, 1, 3, 2, 7, 9, 8, 14, 13, 15]⟩
private def r6_62 : Rule := ⟨0xb9a758643210, [0, 5, 4, 6, 11, 10, 12, 2, 1, 3, 8, 7, 9, 13, 15, 14]⟩
private def r6_63 : Rule := ⟨0x9ba758643210, [0, 5, 6, 4, 11, 12, 10, 2, 3, 1, 8, 9, 7, 15, 13, 14]⟩
private def r6_64 : Rule := ⟨0xa9b758643210, [0, 6, 4, 5, 12, 10, 11, 3, 1, 2, 9, 7, 8, 14, 15, 13]⟩
private def r6_65 : Rule := ⟨0x9ab758643210, [0, 6, 5, 4, 12, 11, 10, 3, 2, 1, 9, 8, 7, 15, 14, 13]⟩
private def r6_66 : Rule := ⟨0xba9578643210, [0, 4, 5, 6, 10, 11, 12, 7, 8, 9, 1, 2, 3, 13, 14, 15]⟩
private def r6_67 : Rule := ⟨0xab9578643210, [0, 4, 6, 5, 10, 12, 11, 7, 9, 8, 1, 3, 2, 14, 13, 15]⟩
private def r6_68 : Rule := ⟨0xb9a578643210, [0, 5, 4, 6, 11, 10, 12, 8, 7, 9, 2, 1, 3, 13, 15, 14]⟩
private def r6_69 : Rule := ⟨0x9ba578643210, [0, 5, 6, 4, 11, 12, 10, 8, 9, 7, 2, 3, 1, 15, 13, 14]⟩
private def r6_70 : Rule := ⟨0xa9b578643210, [0, 6, 4, 5, 12, 10, 11, 9, 7, 8, 3, 1, 2, 14, 15, 13]⟩
private def r6_71 : Rule := ⟨0x9ab578643210, [0, 6, 5, 4, 12, 11, 10, 9, 8, 7, 3, 2, 1, 15, 14, 13]⟩
private def r6_72 : Rule := ⟨0xba9865743210, [0, 7, 8, 9, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15]⟩
private def r6_73 : Rule := ⟨0xab9865743210, [0, 7, 9, 8, 1, 3, 2, 4, 6, 5, 10, 12, 11, 14, 13, 15]⟩
private def r6_74 : Rule := ⟨0xb9a865743210, [0, 8, 7, 9, 2, 1, 3, 5, 4, 6, 11, 10, 12, 13, 15, 14]⟩
private def r6_75 : Rule := ⟨0x9ba865743210, [0, 8, 9, 7, 2, 3, 1, 5, 6, 4, 11, 12, 10, 15, 13, 14]⟩
private def r6_76 : Rule := ⟨0xa9b865743210, [0, 9, 7, 8, 3, 1, 2, 6, 4, 5, 12, 10, 11, 14, 15, 13]⟩
private def r6_77 : Rule := ⟨0x9ab865743210, [0, 9, 8, 7, 3, 2, 1, 6, 5, 4, 12, 11, 10, 15, 14, 13]⟩
private def r6_78 : Rule := ⟨0xba9685743210, [0, 7, 8, 9, 1, 2, 3, 10, 11, 12, 4, 5, 6, 13, 14, 15]⟩
private def r6_79 : Rule := ⟨0xab9685743210, [0, 7, 9, 8, 1, 3, 2, 10, 12, 11, 4, 6, 5, 14, 13, 15]⟩
private def r6_80 : Rule := ⟨0xb9a685743210, [0, 8, 7, 9, 2, 1, 3, 11, 10, 12, 5, 4, 6, 13, 15, 14]⟩
private def r6_81 : Rule := ⟨0x9ba685743210, [0, 8, 9, 7, 2, 3, 1, 11, 12, 10, 5, 6, 4, 15, 13, 14]⟩
private def r6_82 : Rule := ⟨0xa9b685743210, [0, 9, 7, 8, 3, 1, 2, 12, 10, 11, 6, 4, 5, 14, 15, 13]⟩
private def r6_83 : Rule := ⟨0x9ab685743210, [0, 9, 8, 7, 3, 2, 1, 12, 11, 10, 6, 5, 4, 15, 14, 13]⟩
private def r6_84 : Rule := ⟨0xba9856743210, [0, 7, 8, 9, 4, 5, 6, 1, 2, 3, 10, 11, 12, 13, 14, 15]⟩
private def r6_85 : Rule := ⟨0xab9856743210, [0, 7, 9, 8, 4, 6, 5, 1, 3, 2, 10, 12, 11, 14, 13, 15]⟩
private def r6_86 : Rule := ⟨0xb9a856743210, [0, 8, 7, 9, 5, 4, 6, 2, 1, 3, 11, 10, 12, 13, 15, 14]⟩
private def r6_87 : Rule := ⟨0x9ba856743210, [0, 8, 9, 7, 5, 6, 4, 2, 3, 1, 11, 12, 10, 15, 13, 14]⟩
private def r6_88 : Rule := ⟨0xa9b856743210, [0, 9, 7, 8, 6, 4, 5, 3, 1, 2, 12, 10, 11, 14, 15, 13]⟩
private def r6_89 : Rule := ⟨0x9ab856743210, [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 11, 10, 15, 14, 13]⟩
private def r6_90 : Rule := ⟨0xba9586743210, [0, 7, 8, 9, 4, 5, 6, 10, 11, 12, 1, 2, 3, 13, 14, 15]⟩
private def r6_91 : Rule := ⟨0xab9586743210, [0, 7, 9, 8, 4, 6, 5, 10, 12, 11, 1, 3, 2, 14, 13, 15]⟩
private def r6_92 : Rule := ⟨0xb9a586743210, [0, 8, 7, 9, 5, 4, 6, 11, 10, 12, 2, 1, 3, 13, 15, 14]⟩
private def r6_93 : Rule := ⟨0x9ba586743210, [0, 8, 9, 7, 5, 6, 4, 11, 12, 10, 2, 3, 1, 15, 13, 14]⟩
private def r6_94 : Rule := ⟨0xa9b586743210, [0, 9, 7, 8, 6, 4, 5, 12, 10, 11, 3, 1, 2, 14, 15, 13]⟩
private def r6_95 : Rule := ⟨0x9ab586743210, [0, 9, 8, 7, 6, 5, 4, 12, 11, 10, 3, 2, 1, 15, 14, 13]⟩
private def r6_96 : Rule := ⟨0xba9658743210, [0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13, 14, 15]⟩
private def r6_97 : Rule := ⟨0xab9658743210, [0, 7, 9, 8, 10, 12, 11, 1, 3, 2, 4, 6, 5, 14, 13, 15]⟩
private def r6_98 : Rule := ⟨0xb9a658743210, [0, 8, 7, 9, 11, 10, 12, 2, 1, 3, 5, 4, 6, 13, 15, 14]⟩
private def r6_99 : Rule := ⟨0x9ba658743210, [0, 8, 9, 7, 11, 12, 10, 2, 3, 1, 5, 6, 4, 15, 13, 14]⟩
private def r6_100 : Rule := ⟨0xa9b658743210, [0, 9, 7, 8, 12, 10, 11, 3, 1, 2, 6, 4, 5, 14, 15, 13]⟩
private def r6_101 : Rule := ⟨0x9ab658743210, [0, 9, 8, 7, 12, 11, 10, 3, 2, 1, 6, 5, 4, 15, 14, 13]⟩
private def r6_102 : Rule := ⟨0xba9568743210, [0, 7, 8, 9, 10, 11, 12, 4, 5, 6, 1, 2, 3, 13, 14, 15]⟩
private def r6_103 : Rule := ⟨0xab9568743210, [0, 7, 9, 8, 10, 12, 11, 4, 6, 5, 1, 3, 2, 14, 13, 15]⟩
private def r6_104 : Rule := ⟨0xb9a568743210, [0, 8, 7, 9, 11, 10, 12, 5, 4, 6, 2, 1, 3, 13, 15, 14]⟩
private def r6_105 : Rule := ⟨0x9ba568743210, [0, 8, 9, 7, 11, 12, 10, 5, 6, 4, 2, 3, 1, 15, 13, 14]⟩
private def r6_106 : Rule := ⟨0xa9b568743210, [0, 9, 7, 8, 12, 10, 11, 6, 4, 5, 3, 1, 2, 14, 15, 13]⟩
private def r6_107 : Rule := ⟨0x9ab568743210, [0, 9, 8, 7, 12, 11, 10, 6, 5, 4, 3, 2, 1, 15, 14, 13]⟩
private def r6_108 : Rule := ⟨0xba9765843210, [0, 10, 11, 12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15]⟩
private def r6_109 : Rule := ⟨0xab9765843210, [0, 10, 12, 11, 1, 3, 2, 4, 6, 5, 7, 9, 8, 14, 13, 15]⟩
private def r6_110 : Rule := ⟨0xb9a765843210, [0, 11, 10, 12, 2, 1, 3, 5, 4, 6, 8, 7, 9, 13, 15, 14]⟩
private def r6_111 : Rule := ⟨0x9ba765843210, [0, 11, 12, 10, 2, 3, 1, 5, 6, 4, 8, 9, 7, 15, 13, 14]⟩
private def r6_112 : Rule := ⟨0xa9b765843210, [0, 12, 10, 11, 3, 1, 2, 6, 4, 5, 9, 7, 8, 14, 15, 13]⟩
private def r6_113 : Rule := ⟨0x9ab765843210, [0, 12, 11, 10, 3, 2, 1, 6, 5, 4, 9, 8, 7, 15, 14, 13]⟩
private def r6_114 : Rule := ⟨0xba9675843210, [0, 10, 11, 12, 1, 2, 3, 7, 8, 9, 4, 5, 6, 13, 14, 15]⟩
private def r6_115 : Rule := ⟨0xab9675843210, [0, 10, 12, 11, 1, 3, 2, 7, 9, 8, 4, 6, 5, 14, 13, 15]⟩
private def r6_116 : Rule := ⟨0xb9a675843210, [0, 11, 10, 12, 2, 1, 3, 8, 7, 9, 5, 4, 6, 13, 15, 14]⟩
private def r6_117 : Rule := ⟨0x9ba675843210, [0, 11, 12, 10, 2, 3, 1, 8, 9, 7, 5, 6, 4, 15, 13, 14]⟩
private def r6_118 : Rule := ⟨0xa9b675843210, [0, 12, 10, 11, 3, 1, 2, 9, 7, 8, 6, 4, 5, 14, 15, 13]⟩
private def r6_119 : Rule := ⟨0x9ab675843210, [0, 12, 11, 10, 3, 2, 1, 9, 8, 7, 6, 5, 4, 15, 14, 13]⟩
private def r6_120 : Rule := ⟨0xba9756843210, [0, 10, 11, 12, 4, 5, 6, 1, 2, 3, 7, 8, 9, 13, 14, 15]⟩
private def r6_121 : Rule := ⟨0xab9756843210, [0, 10, 12, 11, 4, 6, 5, 1, 3, 2, 7, 9, 8, 14, 13, 15]⟩
private def r6_122 : Rule := ⟨0xb9a756843210, [0, 11, 10, 12, 5, 4, 6, 2, 1, 3, 8, 7, 9, 13, 15, 14]⟩
private def r6_123 : Rule := ⟨0x9ba756843210, [0, 11, 12, 10, 5, 6, 4, 2, 3, 1, 8, 9, 7, 15, 13, 14]⟩
private def r6_124 : Rule := ⟨0xa9b756843210, [0, 12, 10, 11, 6, 4, 5, 3, 1, 2, 9, 7, 8, 14, 15, 13]⟩
private def r6_125 : Rule := ⟨0x9ab756843210, [0, 12, 11, 10, 6, 5, 4, 3, 2, 1, 9, 8, 7, 15, 14, 13]⟩
private def r6_126 : Rule := ⟨0xba9576843210, [0, 10, 11, 12, 4, 5, 6, 7, 8, 9, 1, 2, 3, 13, 14, 15]⟩
private def r6_127 : Rule := ⟨0xab9576843210, [0, 10, 12, 11, 4, 6, 5, 7, 9, 8, 1, 3, 2, 14, 13, 15]⟩
private def r6_128 : Rule := ⟨0xb9a576843210, [0, 11, 10, 12, 5, 4, 6, 8, 7, 9, 2, 1, 3, 13, 15, 14]⟩
private def r6_129 : Rule := ⟨0x9ba576843210, [0, 11, 12, 10, 5, 6, 4, 8, 9, 7, 2, 3, 1, 15, 13, 14]⟩
private def r6_130 : Rule := ⟨0xa9b576843210, [0, 12, 10, 11, 6, 4, 5, 9, 7, 8, 3, 1, 2, 14, 15, 13]⟩
private def r6_131 : Rule := ⟨0x9ab576843210, [0, 12, 11, 10, 6, 5, 4, 9, 8, 7, 3, 2, 1, 15, 14, 13]⟩
private def r6_132 : Rule := ⟨0xba9657843210, [0, 10, 11, 12, 7, 8, 9, 1, 2, 3, 4, 5, 6, 13, 14, 15]⟩
private def r6_133 : Rule := ⟨0xab9657843210, [0, 10, 12, 11, 7, 9, 8, 1, 3, 2, 4, 6, 5, 14, 13, 15]⟩
private def r6_134 : Rule := ⟨0xb9a657843210, [0, 11, 10, 12, 8, 7, 9, 2, 1, 3, 5, 4, 6, 13, 15, 14]⟩
private def r6_135 : Rule := ⟨0x9ba657843210, [0, 11, 12, 10, 8, 9, 7, 2, 3, 1, 5, 6, 4, 15, 13, 14]⟩
private def r6_136 : Rule := ⟨0xa9b657843210, [0, 12, 10, 11, 9, 7, 8, 3, 1, 2, 6, 4, 5, 14, 15, 13]⟩
private def r6_137 : Rule := ⟨0x9ab657843210, [0, 12, 11, 10, 9, 8, 7, 3, 2, 1, 6, 5, 4, 15, 14, 13]⟩
private def r6_138 : Rule := ⟨0xba9567843210, [0, 10, 11, 12, 7, 8, 9, 4, 5, 6, 1, 2, 3, 13, 14, 15]⟩
private def r6_139 : Rule := ⟨0xab9567843210, [0, 10, 12, 11, 7, 9, 8, 4, 6, 5, 1, 3, 2, 14, 13, 15]⟩
private def r6_140 : Rule := ⟨0xb9a567843210, [0, 11, 10, 12, 8, 7, 9, 5, 4, 6, 2, 1, 3, 13, 15, 14]⟩
private def r6_141 : Rule := ⟨0x9ba567843210, [0, 11, 12, 10, 8, 9, 7, 5, 6, 4, 2, 3, 1, 15, 13, 14]⟩
private def r6_142 : Rule := ⟨0xa9b567843210, [0, 12, 10, 11, 9, 7, 8, 6, 4, 5, 3, 1, 2, 14, 15, 13]⟩
private def r6_143 : Rule := ⟨0x9ab567843210, [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 15, 14, 13]⟩
private def rules6 : SplitRules := [
  [],
  [],
  [],
  [r6_2],
  [r6_1, r6_2, r6_3, r6_4, r6_5],
  [r6_1],
  [r6_2],
  [r6_1, r6_2, r6_3, r6_4, r6_5, r6_36, r6_37, r6_38, r6_39, r6_40, r6_41],
  [r6_1, r6_36, r6_37],
  [r6_2, r6_36, r6_38],
  [r6_1, r6_2, r6_3, r6_4, r6_5, r6_12, r6_13, r6_14, r6_15, r6_16, r6_17, r6_36, r6_37, r6_38, r6_39, r6_40, r6_41, r6_48, r6_49, r6_50, r6_51, r6_52, r6_53, r6_72, r6_73, r6_74, r6_75, r6_76, r6_77, r6_84, r6_85, r6_86, r6_87, r6_88, r6_89],
  [r6_1, r6_12, r6_13, r6_36, r6_37, r6_48, r6_49, r6_72, r6_73, r6_84, r6_85],
  [r6_2, r6_12, r6_14, r6_36, r6_38, r6_48, r6_50, r6_72, r6_74, r6_84, r6_86],
  [r6_1, r6_2, r6_3, r6_4, r6_5, r6_6, r6_7, r6_8, r6_9, r6_10, r6_11, r6_12, r6_13, r6_14, r6_15, r6_16, r6_17, r6_18, r6_19, r6_20, r6_21, r6_22, r6_23, r6_24, r6_25, r6_26, r6_27, r6_28, r6_29, r6_30, r6_31, r6_32, r6_33, r6_34, r6_35, r6_36, r6_37, r6_38, r6_39, r6_40, r6_41, r6_42, r6_43, r6_44, r6_45, r6_46, r6_47, r6_48, r6_49, r6_50, r6_51, r6_52, r6_53, r6_54, r6_55, r6_56, r6_57, r6_58, r6_59, r6_60, r6_61, r6_62, r6_63, r6_64, r6_65, r6_66, r6_67, r6_68, r6_69, r6_70, r6_71, r6_72, r6_73, r6_74, r6_75, r6_76, r6_77, r6_78, r6_79, r6_80, r6_81, r6_82, r6_83, r6_84, r6_85, r6_86, r6_87, r6_88, r6_89, r6_90, r6_91, r6_92, r6_93, r6_94, r6_95, r6_96, r6_97, r6_98, r6_99, r6_100, r6_101, r6_102, r6_103, r6_104, r6_105, r6_106, r6_107, r6_108, r6_109, r6_110, r6_111, r6_112, r6_113, r6_114, r6_115, r6_116, r6_117, r6_118, r6_119, r6_120, r6_121, r6_122, r6_123, r6_124, r6_125, r6_126, r6_127, r6_128, r6_129, r6_130, r6_131, r6_132, r6_133, r6_134, r6_135, r6_136, r6_137, r6_138, r6_139, r6_140, r6_141, r6_142, r6_143],
  [r6_2, r6_6, r6_8, r6_12, r6_14, r6_18, r6_20, r6_24, r6_26, r6_30, r6_32, r6_36, r6_38, r6_42, r6_44, r6_48, r6_50, r6_54, r6_56, r6_60, r6_62, r6_66, r6_68, r6_72, r6_74, r6_78, r6_80, r6_84, r6_86, r6_90, r6_92, r6_96, r6_98, r6_102, r6_104, r6_108, r6_110, r6_114, r6_116, r6_120, r6_122, r6_126, r6_128, r6_132, r6_134, r6_138, r6_140],
  [r6_1, r6_6, r6_7, r6_12, r6_13, r6_18, r6_19, r6_24, r6_25, r6_30, r6_31, r6_36, r6_37, r6_42, r6_43, r6_48, r6_49, r6_54, r6_55, r6_60, r6_61, r6_66, r6_67, r6_72, r6_73, r6_78, r6_79, r6_84, r6_85, r6_90, r6_91, r6_96, r6_97, r6_102, r6_103, r6_108, r6_109, r6_114, r6_115, r6_120, r6_121, r6_126, r6_127, r6_132, r6_133, r6_138, r6_139],
  [r6_1, r6_2, r6_3, r6_4, r6_5, r6_6, r6_7, r6_8, r6_9, r6_10, r6_11, r6_12, r6_13, r6_14, r6_15, r6_16, r6_17, r6_18, r6_19, r6_20, r6_21, r6_22, r6_23, r6_24, r6_25, r6_26, r6_27, r6_28, r6_29, r6_30, r6_31, r6_32, r6_33, r6_34, r6_35, r6_36, r6_37, r6_38, r6_39, r6_40, r6_41, r6_42, r6_43, r6_44, r6_45, r6_46, r6_47, r6_48, r6_49, r6_50, r6_51, r6_52, r6_53, r6_54, r6_55, r6_56, r6_57, r6_58, r6_59, r6_60, r6_61, r6_62, r6_63, r6_64, r6_65, r6_66, r6_67, r6_68, r6_69, r6_70, r6_71, r6_72, r6_73, r6_74, r6_75, r6_76, r6_77, r6_78, r6_79, r6_80, r6_81, r6_82, r6_83, r6_84, r6_85, r6_86, r6_87, r6_88, r6_89, r6_90, r6_91, r6_92, r6_93, r6_94, r6_95, r6_96, r6_97, r6_98, r6_99, r6_100, r6_101, r6_102, r6_103, r6_104, r6_105, r6_106, r6_107, r6_108, r6_109, r6_110, r6_111, r6_112, r6_113, r6_114, r6_115, r6_116, r6_117, r6_118, r6_119, r6_120, r6_121, r6_122, r6_123, r6_124, r6_125, r6_126, r6_127, r6_128, r6_129, r6_130, r6_131, r6_132, r6_133, r6_134, r6_135, r6_136, r6_137, r6_138, r6_139, r6_140, r6_141, r6_142, r6_143]
]

private def jobs6 : List Seed := [
  ⟨[0, 0, 0, 0, 0, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 576, 2080, 1056, 544, 480], 5, 1, 480⟩,
  ⟨[0, 0, 0, 0, 0, 1], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1089, 576, 2080, 1056, 544, 480], 7, 2, 1504⟩,
  ⟨[0, 0, 0, 0, 1, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 577, 2080, 1056, 544, 480], 9, 3, 2016⟩,
  ⟨[0, 0, 0, 1, 0, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 576, 2081, 1056, 544, 480], 7, 2, 2528⟩,
  ⟨[0, 0, 0, 1, 0, 1], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1089, 576, 2081, 1056, 544, 480], 9, 3, 3552⟩,
  ⟨[0, 0, 0, 1, 0, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 576, 2081, 1056, 544, 480], 9, 3, 3552⟩,
  ⟨[0, 0, 0, 1, 1, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 577, 2081, 1056, 544, 480], 11, 4, 4064⟩,
  ⟨[0, 0, 0, 1, 2, 3], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1092, 578, 2081, 1056, 544, 480], 11, 4, 4064⟩,
  ⟨[0, 0, 1, 2, 0, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 576, 2082, 1057, 544, 480], 9, 3, 3552⟩,
  ⟨[0, 0, 1, 2, 0, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 576, 2082, 1057, 544, 480], 11, 4, 3552⟩,
  ⟨[0, 0, 1, 2, 0, 3], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1092, 576, 2082, 1057, 544, 480], 11, 4, 3552⟩,
  ⟨[0, 0, 1, 2, 1, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 577, 2082, 1057, 544, 480], 11, 4, 4064⟩,
  ⟨[0, 0, 1, 2, 1, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 577, 2082, 1057, 544, 480], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 1, 3], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1092, 577, 2082, 1057, 544, 480], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 580, 2082, 1057, 544, 480], 11, 4, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 2], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1090, 580, 2082, 1057, 544, 480], 13, 5, 4064⟩,
  ⟨[0, 0, 1, 2, 3, 4], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1096, 580, 2082, 1057, 544, 480], 13, 5, 4064⟩,
  ⟨[0, 1, 2, 3, 0, 0], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1088, 576, 2084, 1058, 545, 480], 11, 4, 4064⟩,
  ⟨[0, 1, 2, 3, 0, 1], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1089, 576, 2084, 1058, 545, 480], 13, 5, 4064⟩,
  ⟨[0, 1, 2, 3, 0, 3], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1092, 576, 2084, 1058, 545, 480], 13, 5, 4064⟩,
  ⟨[0, 1, 2, 3, 0, 4], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1096, 576, 2084, 1058, 545, 480], 13, 5, 4064⟩,
  ⟨[0, 1, 2, 3, 2, 1], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1089, 578, 2084, 1058, 545, 480], 15, 6, 4064⟩,
  ⟨[0, 1, 2, 3, 2, 3], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1092, 578, 2084, 1058, 545, 480], 15, 6, 4064⟩,
  ⟨[0, 1, 2, 3, 2, 4], [2112, 640, 1152, 2176, 768, 1280, 2304, 1536, 2560, 3072], [1096, 578, 2084, 1058, 545, 480], 15, 6, 4064⟩
]

private def word6_0 : Nat := 0xbf612325346ba8070000000deca2464a6b5650260000003ee05baa98a68a80e00000017e783664454a6a01c0800003eb29d1a11a11a0438000000fbacd433222a32d00e0400003f5a5e5418a08130e00000017eb2bc6045504261c0800003dd66ac191150109c30200080fac8757026a86110e00000037775d18c88aacc40381000008d6bda82e345470a1180800206fd4666294a35a8218000000fba894c54b4f344070200000f759a83142d38d101c0800007eba614b91151b28460200001f7321b96a2b49500e0400001f56760ccb1156328430e00000bbea6870e4d591a01c08000046ace9282e64556ca10c38000077b4468c2d6a5a04c0000003eaf50d185a70c40981000007d5d19185ab0c40580000007d5ea1a30b4e1880b0200000fab6354616ac310160000101eeaf50d185a70c40581000407d41d5a85a95a81180000007d5ea1a30b4e188130200000bf50756a16a56a0460000101f57a868c2d386202c0800003dd5ea1a30b4e1880b0200080f70a9c30b4f1b0070000000bf3c1386169d3600e00001017eba870c2d585a01c0800003ea5d21c50b4ee50130200080bf3c1386169d3600e0400001f57707142d325404c0800003ebabd438a16992a0464c00001f5056b2169d7301600000017e5822e42d4ae902c0800003ea7115485a75c40580020005ddd7465216a9310160408001ee6295216b1b100e0000001f56e82a42d53a204c08000037ad8b5485ac4c40581000005fae22a90b4eb88230200000bf57465216a9310160400001f5ddba3290b549880b2600000bf2c119616acac80e040000037cb046585ab2b21181020007d61d5a05a15a10380000005f8c22b58b56354070004000dc69434416b42d50e0400001eeb288d585ac4b40381020000fa437340b423428b0000080bb9908cd52d58d502c0010202f16c0d105ad4b50381000005ddd7354416a82140e040800177361d5a05a15a10381000400b8d7a868c2d386210c10102007d627082d0c58a2c0000002fc844e1a5ab8ba0580020007ba509c30b5a174070000080bf278270c2d3a6c01c00102006facce105a60854581000007bac1298a969e6880e0408001f52e90e285a77280381000407d497487142d3b9401c1010203dde84e185ad0ba0381000005f9ac1386169d3600e0408001ee7487162d391501c0800002fcce21c50b4ed50070204000f73b707142d325401c0810003ea8bb8386169d2a0261c00001eef9dd438a16992a00e4c0800037d627082d0c58a3408000035fa509c30b5a174070200080bf14f04e185a74d82182020405df47068696ae2a81c04080003e45d99c20b4c10a8b0e00000bf6add1a285aa4a80382020405f9e3691a285a75a8038b000400dda26d23450b4eb50431c04080f7035a90b4f588070000000fa9c295296a18d00e0008001f53886a52d4b1a01c0800003eacba0a90b54e88070204000de906d52169e7100e0400001f5d30ad485a84b42301020005de9a4652169d7100e04080017e2c8ca52d4b2a02c0800003eaf9a4652169d7100e2c0000177d5d19485aa4c40381020000f9675d19485aa4c42187020000deac119696ac8c8460408001ee43232c2d38e901c0800003dc98465a5ad2520381000007d5958232d2d591901e1800003ea65c0cb0b4cbc8070204000d7e8e032e2d5d510340820003ddf19a032d2d32ea01c98100035eb30b4b0b589b00702040001f32ae08cb4b56464238604000f71b4872e2d691a01c08100037a8e348d2c2d3cd401c58100005d8b5e3834b4b589a843321c000deb16a26659c280b0000000bf516444bcab6500e0400001bd6c5a8999670a02c0000007dd651a225c51b28130200001e33d4226045c0a870000000bf516444bcab6500e0400001852f508981190261c0000202ef60b2265e54b28070200080fab74644c6ac8500e0000003eeb04b512f28d940381000008f9d78544caab850a40000103eeb3583225d51b28070200090deb0b52655a42c070000000bf211584bcab6680e0400001eeae8d4989191304c00100005d6096c45e45b441302040001ebab52665a42c130000000bf211384baaea58160400001afcc294995694b01c0000202eea8c9ca5c54c2c070200080f75746a4c48c8980e0008001eeb04b622f22da20381020007ba1784a4c48ca98260008101afb4ea1c25a4644c150208080bf072145e5ad440700000001f30e428baaea882604000003e61e85175595104c00000075f66a2145c51b44130200001bf5ae628b08508c0e000010170a2cc516156d181c0800003dcedd19458418460702000801bd61ea5175591104c00002070fa097145851b46870200001bbbbab18a2e296220381000485f842e22eabaa60580000007d48a5c45e5644c0700000801f110b88baaea98260400001afd750e22e22e220981000405df086c45e55b54070200000bbe0e4a8bc8da880e0400001eeae8d518d191104c08000006aae13588ba8b688261c0000177c21b117956d501c08000006f48c6c45d55b50130200080d7ea1db1179191102c0800203dd5d1aa31a32220381000007d4dd60d117516d101c5800003eb9bc2546346544160200080f72ceea1c45c45c44130e00080bf5b0bc8b08509c0e0000003773682f22e29626038000040ea3095e45845d46070200000d7dd4479175171101c0800203dcad9de4584082e074000001172b68cd42d28616188100080ebf514ca8bca36a0160400003eeac5b918d191101c0800003ea6ea24c8ba8b6880e2c0000177ad8d4a31ab222098100000fd69d3510a2e28da209a300000df9872a25e46ca8070000001bbd82c8897956ca01c08000047d739512eaa0150380020005dec16444bcab6500e040800037ac3d512eab214098002000fbacd60c897546ca01c0810043eae82d42ea8e64038000000fbad11a25d59c28070200000f7574668971470a04c08000046fa8cac25d55b301302000011f5ce544baa80540e0400001852f508981190261c0800003eace16444bcab6500e2c0000037ac3d512eab2140981000008fac78544caab850860400021f5474b0644baa3650261c00003f542a70979590b01c0010003ea854e12f2b2160381000006bcdd4384b48c89826040800037a865612eaad980981020005f906ac25e56434070200000f72614a4cab4a580e0400001f5650cac25d55b30071600000d7ea1db0979690a02c0810003dc63c252624654c130204000f7566ea1c25a4644c130e04000bbab42789714b0b01c0800006ee6d11e25a46c4c070204000171ae8cd12e28e14188202000df8354c2f296520380000007d550a165c52bc4070200000f750ed30b4a68880e0008001f5d68d0b2d285a80b01020005df66a9860428a5870000080bf2d152cb08514c0e0400001f552850b2e295e20381000400ba9af030c4818830e00081002fd6cc0b2d205a10381020005f9d3468596942d404c1010203dc296a1694d2b01c0000003ea452d4332ae340380000407b88a5a85a534ac070200000f72b466a169430b04c0800202fd453132f2b1c40381000007ba876a85e50c280702000001f56354ccaa9850460400001eeeed1a265c50b28072600000175b084cbab06140e040000177a453132f2b1c40381000400b95af050c48880b0e0400101ee4e8c9989192901c0800003eb5ab304cb48860c161c000003eade15332aa6142901000407d53d28d132e285940987000407d5d85aa58418ca070000001d797416a971473204c0000207dc44ad12d23ac60381000006bd5a2354b4b1858260400101eeaeccd12c20c150981000008df514c58b8ab71026040000377c1c8b175534a02c0800003dd58b5431ac6140981000000d53c2c8997952ca04c38000005f98762c5c50d28130200001ded68b98d534c40b0000000bf20d1721cb5b080e0008001eeb422e43566e101c0000202eea8a8b90e55b84070004080deb8e96a908608c0e04000017776b05cc5296220381020007d759a96816816842c0400101ee66dc0b50b50b50150404080fafa446998a5c980e0400001ee641b1a6728ea80381020007bb538565c4ac8982c0408001f5a5dc232ca51950130e00000f762eea232ca519500726040001ab959099ca808c0e00000023eb34662a421422c70002000ebec999aa908408b0e00001037e365ccc508420458700080811ab959099ca808c0e04000003eb34662a421422c701020006bec999aa908408b0e04001017eb65ccc50842045870404080d7d91e35521081161c0800007dd6caf18a108408b4a0808003ee75cacd4c84304615040008117536518c50b4e34425020880117e87581571401321c08000075e55a13861ab32e00e08080023e70b61539501581c0800002eec82dd50e52d50070204000d7ba7375095091021c0810003eb4b99ba414852840e1c00001ee59d19baa1aa12a00e1c080003ed61ceaa421427070100000ddf1a0e715313b130941010007dd6c3740838a36812a0808003853743740838a36810e4c00003f5e74b4670c29385305918100047b61ae5426423408e0204000b853ac78105280aac587000007c2d866a107546d023808200070aee866a107546d021c58000078ca567571071071026420202046a7eaceae20e20e20471300040fd7e335b818998998983984101037ea2a31b39591901c0000202fc84463672d6b20380020005dd51518d9cac8c80e0008101af504c53ad2859a0381000406bd51294e949e7080e0408001eebad18a70a4e3841604040801f5d094c3aa8614160400001afa682538ead1c40381020007ba906c4e9c9c7100e040800177ce029e95534a02c0800003dc5a1314eb4a16680e1c000017ed58c53b0ab2140b01020007bab568c538d285980393020006becd0d4c3aa06110e0400101afb343530ea818443810200071ad961c987540c23300820202fcecc6c4c38a06110e08081017e2d9193a6296540701000407d53d319130eaa1844387000405dd66744c44a8a210e0408001f54f4c6c4c38a06110e1c08001eeb6196a61e50308950208080faf7a5d444cb8a16502d0c08101c6f3465006a8684c38000040e1f4d19401aa1a130e040010187c7465006a8684c381020005195b6628329061985408004068f75af142148410b2a08080023eae044bc888150e00000017ee1ca89791b2a01c00100030a6e8112c22d850381000007b8c1a444ba8b7500e04080003571ea8975500a81c00002006f587a945d56444130004080d7d905a897166ca04c0800202fd65b8428b8a3688260408201f5a1384ba8c9980e0000001ee42a70979192b01c0010003ea6e0e12d232260981000006bcdd4384b48c898260408001f5342d097516f401c0800003dc50a9c25e464ac0702040001f2af084b4848450e0400001afd43b612f2d2140581020007bb4383a634a5a982c0408001f5acdc1c25a4644c072600000f7566ea1c25a4644c130e040001f595304bca805c0e0000101773682f22e296260380020407d4d11e25a46c4c070200000bb9b44789691b1301c0810003dd5cb9a2584182a130200080171ae8cd12e28e141882020406bf482d44b8b3650160400101afc68c6545d51b500b0208080c3eae404bcb00551a0400001ee3839512f236540701020000b9d2ed8a30860a1160408001f5a5dd1a2584182a071600000bf2668d1d25a46c4c071604000e3571ea0975500a83808002038d730f544baac8507004082003eb091aa31d51ba8380404080dee3e416a25c59b280b2600080fafc75a3444b88b710348c08101ee14b50b4a69580e00000017e3816a1694b2b01c0010003dc452d42d29a560381000007b8da0b50b4a59982c04080002eb620597560c181c0800003dd550a165d5a384070204000d7ea1da61694d1101c0810003dc8d1918d28dd80381000007d6b3660596902d082c38000007d611aa31d55b88230240000f7566d1a165a50b50130e04000bbd341999694ad401c0810003ea453132f2b1c40381000007b910ae31d51bb0070200000faa6683332d295a8038b000007d751744cb8a16504c0408001f5c48d518ea8dd40b01020007d7bca8d132d231c209a3020000f560d5d0bca1868340408001afa48b518f28de40581020007d6bea89132d235e20587020005de93468634ab6a0160408001f5ef2b304cb481644168c08001eeafa8354cb48c748164c080002eee9aa8d132d231c21293160007b9835a91e51d28070000080bb9d816a1694b2b01c0010202fd452548f2adc40381000005de9149523cab7100e0408001c6ae90d48eacc444381000406bc9b416a1694b3305408202035fa836a91e51b280b0200080bbb3b02d42d296560382020400deeccd523aa81110e0408001c67a90a4614642a1c0800003eb4b14b523cab3100e2c0000185d2e2148c28d844381020005fa97452d48f2acc4038b020007b8d61da61694d1101c10102035fad23291d51b28070200080f733ed23291d51b280716000801f334e1548eaa5c42882020407ba946d05a85a52ccc161604080bbb41aa6479526501c0810002fc8154c8f2adca0381000007d560a991d5498c0702000001f168354c8f2a4ca0987000000de9075323aab710260408001af73314c8d284aa0981020000f4d783b4c8f2c4c40987020000dd50d5323aa9330260408001ee5684cc8eac4c60381020005f8b5464cc8eaa4c60587020007b8ca463234a36a80e04080003e58d075323aab710261c08001f52f4b833234a1298261c08001f5eb6b350cc8d284a60399260005fad3412a47566e202c10102035e7064a91e5ad880e0204000f719413a46946d501c0810003dcf9b412a47566e201c58100035e69a09523ab3710260808100354753412a47566e20c83810203eaec4cd2c20c630380000406bcda0b94b4b4898260008101ee22c689691d2b01c08000035ead11aa5a45cc4130204000f7576665161061184c08002007da88a9c5d55b841a02000801bd3063152e28dd40c82020407b8e0e538b4a98a81c040800146a750a46146c222c08000037b4e1642cb4ae688161c00001c6548b568d28d884581020000f8d5059162d22dd2098b020000df561ea517559110640810403d0a9a1ad1a5608c9a0200080faf3a0969c5a51b440b260008017e422b317516e904c0810002fc433662d2b22a0381000006f510b591d59b84130200000bf7c443662d2adaa0393000000bee0ed98b48c888260408001f55835662ea32520701020006f6c346b234a3688340408001eef7512d98b48b6881658080003ed518c388860d160000001ee22a31c651cec01c0000203eaacc530d221830381000006bd5b314c348860c0e0400101eea652530f2a1850b01020007b9eb4629c6942cc0581010202efaca4a61e5430a070204000bf3a682738d295a8038202040719568881e50c22870200000bf261a364791b6101c08002035ea9aa561c43380870200080ded2a546b0ca19910387000007b8b5684638eac5980387000405df5ac15332a58500e040800177c9878a95a50c34250204100f73b0dd130e281844a82020407d7bca5c530d221830393020007d7bd2d18c71a46344164604080f8290aa187568e823808100006ef5c54ac3a847011a080810037d699aa61d503088d02041001756a43aa61a423a08b0e040001a9795c54ac3aa06211c8c08100352f2a729587508e02389810203ea9e391ca561d42380870e64000f7767556e0e12d2322603c3700406bd6055333aa69581610001017e59aa6479526501c08000007d4a0d530bca5948261c000003ec683a991d55b88160204080d7b998a6469425501c08100007a6bc1da6479626204c38100035f65c2d30b4a36882a040820035a74a35a616946d105838102037b530e952b4a18700e0808100377a9a9891e5408c870404080d7b475a09523ab37100e3808100373352c42d280274381020000d6bd352c48d280264387020000f93f662ecac214264587020007d7168ec0b523aab3100e643800035d6539891a5004c870208080fa97a906bd2b48e8984c1c08101f53f59063656916d10583810203dcd1f8da09523ab37100e398810146b1ea5891a5004c8d0204100bbf2b484652b4ab6681a1c08201eec8a3e9a1d9995344c071c64080faa3bebf1343b334a18980e37119017e4c350e2eab2c20701000407b916acd9d5a4a40702000001f528350d2f2b2c20987000000bf161d8716943540540810403dcf162cd9a56444160204000f77ce8761d5a50950072604000a35a5851e0a58110e0000101afb2674a3421022c381000406be9933a51a1081161c08202035f643ab4e84204c870000081f75b0dd1a62280264a82000408badb28d1131a7194188404040dfa8a8c6ce564640700000801f2b8231b3559190980010202fd6c25378214350381000005de9a094de8a58d00e0408001f576cc5360a60151301000400f6eb4629b85390a0d010102035f6686a6c5500688702000801bdb3435362a80344681040406beca644d8ab00d10e0408001f536129bc10a1a81c0800003ea9ed0d4d8aa00d10e1c00001af598353952d0ca0381020007d53d3435362a80344387020007b9d94e89b81081a29410102035f5b3aa72842088870200080fa97a53a26e042068874600080f73b0dd1362280344a82020407d6e376a216544cb881646040801f558285b95525c09808100037aa850b72ac4b80381000007d4b58285b95525c01c3800003eaed1a16e24c950160204000f77aed1a16e24c950076204000bbacc2a5cc54a6c01c0810003dc5ab4285b95625c01c38100007c6b22971556688460204000a37aecb816c24c942072604000176accb4685b8932540c43870003dd5d8caaf04082a070000081d7dae86557a286140a8004040fb9db1955e0810540e0400101af7ad0caaf450c28150404080f752ecc5360a60150a81000808bad74b8abc108222341000207ea56b42869cd38e106810402045ef5a5c55e0841111a0808101c674c75077214444701000407b9ef697157821044438b000407c1dc730abb141022701010203dd59d6074e392a5a80713020407a15b29d1370210345c0404040d1ad6cea9ca1082227010002046a6eb29d137021034473100040ebdd3412e3c94b130541010202fc9868bd0d565840e0200080e2aa6a8c3b10c232580800203dd9ab422ebd1430b01c9800202fc7064bd15565880e0204000fabc6c8f341062a2580810002fd99b412e3c94b1301c98100038b630e97a648ca886808081002f7ad2a3af04208c8d0404080f83d4e41d76282064e02020407d7b5a8ca3a6b463840e26040801ab86c8f341062a2380810003dc5f421ad3554c6b01c5810003dd77b31ad3a1081321cc810003eb7e564c6b4e84204c87321c000f83b0cd586aa0c444e01020800d4dd653a34e04204c8e62040801aac6d04e4e54e44c380804101f4595d8469522022ce02020407d7e7ad0ce8d550c280e6204080d7b80b50b4b5d581a000000577d066a16a96a904c0800003ea5e15a25aa628c130200002bf358384b52ba6026040000035c8e15a25aa628c232600000bbd1a2a4b4d58588604000017e2960e12d4ae980982020006be466b4565aeb00d0000002bf110b88ad9d5580e0008001afd01ad15566ec01c00000046e68c5c45595a701300080011b98f264ab481540e040000037783c992ad32540982020005f9430589ada94e80e0800003eed6ea132547142c160208001f71a8384a98b8e80e0400001f5282ce12ad72160382020005f9d383a627624e0260808001eee6dc1c2548d22c072600000bbf2e8adc25695230072604000faeae2c4a1050530e0400001f5cb38a92841414c381040006bce22a71a332b180e0800003773268d425006d09870204002bf1b1e54942840c61c1000202ee4d232b1a3638d02604002022f36ea3284a71a66062081010347c2951b43392a21c00002007c68c546d595170130008080f75d622ca0c20cc0e0400001f528688b2aba6340381040006f59b022da39d3100e0400201eea8dc1171171170130204100bbac11b1b5a3a6c01c10002038d8d18d8caaea4e0a40410101f528294b2aba63c0381040000f93501655d4506070200000bf628294b2b475d2038b000005dcd7a52ca02a40c0e080800037ecd1a52caaa98d0270c080017774e2296d452c68070404080fae6e8c595254a101c0800402eecaa158595ab8e102c3800202efab7852ca92a5082604082002efaa37045c45c45c10c98104007c88c5465575570130208000bf3c622da01da140e04000017eec445c56e26a02c08000007c551a22dab292d0261c0000037641c8b6ad72540981040005df67822e2a6ab081a0808001eecd5d422da8628c80e4c0800037b9894b8a9c9521282020005dd66862e2a6cb08160808001772b5a862da8658c8161c0800177af59852da86a4c80e4c08000352f7b2e10b6a189322187260005ddc9a151b403b4221c0820202fc5044d6d6d2d7007040400017dce951c43042c23410100006f539a151b403b4222c38100038ced3720da9181112c0408201eeb99ba885b45386204d1820202fc6e8d1a50a1085870400001bf59a346942842161c0820003dc55af230a10210b2608081017e2c329e2aeb2c40582000008f8b854c55d4509870200000bf334529e2a4adc40587000000df561d4f152c30a04c081000aeea9753d10a2088870404000bbf4e8753c54b0c28072604000bf14117295ab92b01c1010003dc8941dd13ce584130208000bbf5a855cc54a5c64072604000f73b314d30c10540e00000037e36846358c75980380040008f91b8231a35d9190980010407dcf4a534c304150381000005fa9a214d631d6500e04100003ea6610a6a966c68260204100faa76629a61820a81c1000006fcac8314d535a6602c04080043db8da314d431a66068080820346d694235847588438200000ddf4703a8ad19a6a01c0820007dd749a3a8a801a4271408202086fb18f22a812d098d0200100a3156c6115063484c387000000df1a7308ab2c10261c0820202fc53903a8ad19a6a01c3810003ead69347515003484c3c3040405df56cea9a12502221c080020b8cf2b0e09aa2b4c421c3800006ee8dc7068ab2c71a054101020be0d6b1cc1142d20c4c393020017bbdd65d4445465c6502d8410103f568550b4f1b1c20382020000fb2b8285a74d8e10980820202eeb02a16ae72d700b0400080f727542d7da13601604000017e2a8aa169e36384070e00000bf26c285ad4d96102c10002006e56b8285a74d8e108c3800202fd8d0742d4b5a6a04c0410101afd5d10b56644c40381020006bce78590b4f344d41187020005df56c685ab2a2620581010202fdf1b2890b58b54b403b2020806bd1c0aa5ab1cd1d01c08202006eb38816b5345060704040001b94f38816b534506070e04000d7acd854b529d2520381020805f8b5ae0a169d36384430e08080bbecdc18b529aaa20702020405f8ef283a16a5ad350230e0808017d2f598169961142070e040001f7cf1ae605aa6845081d18700007dd9361c0b4ed41850393040400fb3f0d94485ac5aa5a0ca2870202fde4109694d736a80e04080042ed4c149714cea8982a08081057e59868bca5a64a40e0200082a32aea3021a520c61c1000006f057c222c2d5d34b8383800007dc9c611956929a582c04002037ecd1b822e23656e102ca800406fc740e1791b519501c040820185b1ea604244414c382020005dd9b0585a474ada20387020007b95af531206200c6580820202fdf3a4585e45baa2203930208071b58c3c5d5652a221a01020817a2caee30212220a65808100087d5a944c5a46d4dc209a504000ddd1d8150e4ebb2c60682020808fb5663b321454d02380810402f0b1d8178d504aaa8c38d04040518ab2c60a42e84a0c587020005f9667411b394a6aa88163438001c63ad675310b101133808082023ea8eb41d4c4ec4dc40b2902080fb9e529983485a9b80990e08001f73fa1b23c0c54d08a0cd230e000dfb561c2f2d6951102c10102035f96224696b53748340808101f5dd59422e29616f101c98202030b61d630847104c870404000bbb360b0b48e95b44070e04000a39af5d0b0836882a130e040001f5ce1a2c2f22dd51104c3870003d1a5364610cea0992c08081003ead1a262d236a6e104d2820203d0e536079072a6811c0808101774c98212f295d55302c70102007c5fb4bd5c42c40444595040406bf77ce9588ea30c59101d19a0203d0b5a6a632b230232701010406fdf1d6d04e6a58d3500e62041011f3b0c6ee42d40444701020800f8a769ad8cac88088873208080bbf67e92067454d29aa05a32c0407c2c719d2852d08264e0104080ebcb561699d33d481a0800003ee3aeb0b52e45b44070e00000bf759405ac6d8dd20681040017d59d2c05ac8b95160387020000f9a31605a94b9696230402080ddd9564c0b4a96a52c150e08080fafc6e9852d53146d101d9020806ee56c112b475d9630342020407eaa62a3586b588190e1010002375f199328434594161c38200068c5595c280ca1a8161c3810002f1d63a070a0b594d298b0e1c0001f2d6959ab448c08c8e02101011f55cda162ad7216e104d2840406ef8d523c54a0aa014c9870804071b9dca99928296882a6583a602007d636cc5ad0a501323808104107a5e999cd08ea12c408732101011f35ab85ad684e80a11c1c08101c6ddd8a9cd08ea12c40950e38080fad2ec65e52d12201a21dc0202137a9e5196a5c25a2260871608084
private def guide6_0 : Nat := 0x5550820800001601602080581605805816020160581601605805816058018160580082080000000780001e000000000001800018000082016058160160581602016058160160581601605816058058060581600221500000000781e01e0780000000000000000780001e01e0781e00000000000000000a00001e01e07801605805816058058160580581605804000000000000000000000000078000781e001e00000781e0781000000000000010000000041e00101e100041e078105816058416058161058160580085400000000000000000000000001e078000000000000000000000000000000000000000000078000780001e000000000000000000000000000000000000028000001e0000000000000000000000000000000000781e0780160580000000000000000058058160580581605804320c8000000004800000320000000000000000000000121201e07800781201e0780078000029000000000000000000000000010781e0781012120004800000c83210581605841605816005400000000000000000000000000000000000004000000000000040000000100040400040000000000000000000040000000100040400100280001e00007810000000000000000000010000000040a840400105816015004800000c840000000000401210040001512120001200000032150004040101001501e048540785000151212000120000003214160580150e00600001800008208190000000000000000000010036000360004360010361000084000e000000000e00000000001900000000000400101004040010018380600006000058016015542082020380e00a80000a00a0000280600000e020020080201605802008058160080580605816000821554020080000000008000000202800001e0000781e0090000000000000000000010000000042a00a8101000400a0000780001e04180008060000080210a0a0000a000001002101000021058160580021554018000060000180000180001806000600001806000600000821500000000000040000404040002150000000000000000100a0a101002840404001500040401010015002854050005406000190061004018400058055502020060180018020060180018000008085550020210100084040400008555006100540185005401850015540180215500615000000
private def word6_1 : Nat := 0x1f5d442cc4d44c8260000001f5a1b8568558500e0000001eeba870a70a70a01c0010003eba88ca2ca8e204c0000003eba88ca2ca8e201c0000003dd7511945951c40980020005fb091a45955d20380000007d65063aa32a3c8130000080bf60634a32abb0070000000fa9a0c754654790260400001f5d446516d4310260000001ee7828696549500e0000001eeba84cc2ca8e201c0800003dd508ce2ca8e501c0000002fc82d19a5955d80581000007bad1a328b2a388070004000d79b418ea8ca8f201c0810003eb548cfccaace02c0000003eada135a5953420380000406bf3634a696545280e0008101f5365063aa32a3c80e0204080bb886b5a32aab8070000000faab816917157080e04000017eb847542caa9901c0800003dd64a0d58b6a264070200080ded213b8b8b3880b0000000fa9a427216d5d100e0400001ee08bb2c6568e80e0000001eeba850c2da85a01c0800003dd66a1430b6a168070204000bf3c214a3a89b0130000000f75d442946d12e02604000017e7858517153500e0000001eeb703122da91902c0800002eec19928cabac02c0000002fc7032a51956b80381000007ba3c252a32a5280b0004000f759a88ca8ca8ca02c0810003eba88ca8ca8ca01c0000003dd7511951951940981000007d6911d45b53440580000007badc2328b6a1880b0200000f7085d5632b2740b0000000f75d41b116d18d01604000017eb419918daa9c02c0800003ebb511951951940581000007bbbc252a32a5280b0200000bf27751195195194188b000007b82b1931b5a980380000005f964232636ad30070004000bbdd708c98daa8c01c0810003eb415a98da91a01c0000002fca606c45b56b20381000007d49a252a36a668070200000f77384a546d4ad02604000017ef49c252a36a568072600000f71c0a76c654750160008001ee7852e22da36202c0800003dceea1390b689880b0204000f7505e4a32a474070000000f75982a696d42d00e0400001eeb2506ac5b51320381020007b842b5d195ab40380000007d4d056a636a468070004000bf2881b316d5ac80e04000003eb2606ca5b55322181020005f8a284a746d5ae00e04080017e45094e8dab5c01c0800002fcb1284a746d5ae00e1c000003ea4e129b1b55382181020007d7ac4e129b1b553803d1020006bf1c0a76c6547500e0408001f52153a52da31e01c0800002fd58a7485d59420381000007bb53852e22da3621243800003dc5640d94b68c74070204000bf3b702e42daaa101c0810003dd8bba84e42da26201cc810002fc894253a36ad700702040001f3469c253636aa70431a04000faf3b29a894a8da85a01f09900037a2c8caacacca01c0000002fd6891959955940381000007d66a232a32a328070000080f759a88ca8ca8ca01c08002007dac6540ca019a2c00000028d6e80a21b45310381000005fae4298636ac64070000080f759708518da89901c08002037a29714acac9c01c0000003dd7506285b45380381000007ba8a654636b270070200000faea246566556500e04000017e2eea232a32a328310e000001f5c0d88d6d54e0460400001a8a45b140dac9c21c0800003eaa9d4428c6d14e0321c00001770a464d6d5a701600000017ef848c9adab4a02c0800002fcb211931b56980380020006beed446516d43100e040800146ca06486d5a440e00000017e5908c98dab4c01c00100035fa4a3328b6a1a8070204000fae05d8a32ac68070000000fabd4284d6d48500e0400001eea2e94a2da85a01c0800003ddce12951b52b40381000006f7a7a89498dac8c01d8800003dd4e16155b52340381000007d7ad85b0a2da85a01cc800003eb85ae22da26201c00000005d46b5c45b44c409800004071a6a1c44344854380000007bae16b88b68988070004000f749467116d13500e0000101afa7505c45c45c40980020407b817ac46b5ac40380000005df612568e2ad64070200000d40af588888989870000000d7ec19b11ad1b100e0008001eeb60d1a35a25a01c08000035e6ea0c68c68c6813020400017499d111a5014b0e0000101eeb8495a35a25a01c08000005d60d2568d68968130200080e331614a62a505930000000bf5b8429385370826040000146223a93d15a190e0000001f562c74a78a70a01c0800003dd4dcc24e440464980020006bddd43853853850260408001ee11a36ccd13500e0000001ee83346d88a8e901c0000006fcf308c8d156c20381000006f53a83323a53d08260400003ee61566478a76101c0800003dc9e14b52952520981000007d757a866468a6a10549800002fc432ac8f156c40380020007b8d14ab23c537100e00080037e21956478ab6201c0800003dc68a5591e29b88070200001bf321956478ab6201c0810003eb93a83323a53d080e4008003eea452ec8d159460381020005f8845d91e2ad8c070200000f7322bc53913b100e0400001bde88a5d91a2b28c073200000f7341666474a76101c0810002fcc9c1d29c89d88130204000f722eea1991a29a84131a04000bf052965e8aba4070000000175ba02d32506140e0400001ee41685995a95901c0010002fd4dc216992a388130204000bf0c5465c8aba8070000000f75d422e34547082604000002eb7111a7220c221c0800003dd6a18b8e951c20381000007b93c296a52a4a4130200000fad66e10b4c951c40693000007d48a5571e2a388070004000bf20898ebd157601604000017ea6e06346346340981020005f8474a53155d20380000006f5581949d29e84130200000deaac4293a54d08260400001f5a1ac5ca548500e0000001f53415a394a71a01c0010002fd68c9971152160981000005faaa3265c454858260408001ee15a31c4569480e0000001eeba846388a71901c08000035f56a118e229c64130204000f753415a394a71a01c0810003ea452ac7314e340381000007d4d0568e529c68070200000faf6452ac7314e340399000007d7114ab1cc538d00e04080017e64e09c74c4ec40981020006f59c682b47294e34098d020007b8568e71152520380000000bf0951ce229d64130200000
private def guide6_1 : Nat := 0x1502020001a0160581600581605805816016058160058160160160580160581601605805816058000805816008160580581601605816000802016008058160580020a0d800068280581605828a016058058058160a01605816016058058160580581605801e1e02400000720821a866000008a00001c81a8660000681a01a0681a0058160580581605805816058000000005605a05605615801a8000560158560000158560a80001585600000681a00280001681a068016058160160581605805816058160040000000000660000000000000000198002800006800002800001a0000001a068016058058160580581605804421080420000421081000000420420000000684000000011080a106a10001a0416058161058160580128a28000000000000000003600000360000a00000000a0000000000d8000280d800028058160160581601605816016058160078108608000000000000000000000000660181605802016058160008084000c80000066028320c800000048000032000000000000000006600000000000000000000019803206802a00002800001a01605816010080000066009012000032100000000198100200000210581600084585858008
private def word6_2 : Nat := 0x6bc529c8b18b560580000007bbe1539113152c070200000f73cc57222624680e04000003ed587ab91131234190e00000faea198993144c070000000faea198a12d44c070000000
private def guide6_2 : Nat := 0x12220838381082601e0781e01081a0680681a01a0681a005816058058160160581600a280380e00000a00a000028280580e0160580e0160581600281800001a0206058160580181605800e08020202058580808161602058185858008
private def word6_3 : Nat := 0x3eac672a66155420380000406f5ba1c5598725080e0000105f5d4428a6e14e02600000017e10d88a6ee4e80e000000035826b114d9a9904c0000203dd448c94de48d02c0000003dd2891929bc91a0580000407d7511929b89180980000007ba8d19c59514a0380000000dde0a334b36294230200000bf3834353352340b0000000bbd63586266a4600e00080017eb7512929b89180382020005f98262a9cd5580580000005dce04c5538eab00b0200000fab6318aa7294600e0000101f5b3506289b31320b01000407d6c3a209b15304380000005deba7441394210870004000bf13817114e3aac01c0820002eedc1a2a5955520580000407d637468a16545481c0008101ee34d23450b6aa700e0404080e3033354b6aaa2070000000175d487226c25010e040000177308cd52daaac02c0000203eba6a1d50b2a2640e0200080bf608b94b94a940b0000000f75d418a16d44c80e0400001f57e9ce04e04a021c0800002ef4e16189ba9380381000007d4bda87142ca89901c5800003dd04a62a5b59320380000405dee04cb1375270070200000f71b48d142daa9c0580800203eba0d5c50b2a2640e0200080f7160996a7325600e0400001f55ce04cb1375270071600000bf56e8d142ca8a901c1000203eb99348d142daa9c01cd000203dd88aa42dc49d01c0000003dd7511929b89180381000007b8e96a20b61262070200000f71ba88c94dc48c01c1010002fc0ead42daaac01c0000003dd7505a85b51420581000005f8155c85bb94a0380000005df608b90b72aa40b0200000f71c455216e24e8160008001eea7505485b89320581040007d70a5485b89320380000007baea0a90b71264130200000d7ec295216e24c8160400001afd88aa42dc49d02c08000035fae05485b89320581000007d79da82a42dc49902c98000007d44465a5bb9320981000000f95c119616ec4c84608080003e86e6816d042516000000147d282d02daca981c0800003dc6d18a90b71264070404000fa8d4a90b71264070000000f74c295216e24c80e0008001eeba82a42dc49901c0800003eb66a0a90b71264070404000d7906d5216e24f00e0400001f5c70a5485b89320381040005fa9c455216e24e80e0808001ee348ca42dc49d01c0800003dcf1c455216e24e80e2c00001f5c6e05485b89320381040007bb333505485b8932039a020000faa1119696ee4c8260410001ee34232c2de29c01c08000037a8e1119696ee4c80e1c00001f5d6e06585b51320381040007d56334065a5ba93203b2020006f51a119616f14e00e0808001bdc8c1119696ee4c80f2808001ee3691a585b59380382020007bba32e06585b5132039a020007d51dd6d019696ea4c80e2f80001bda0c68aaf45180e0000001ee9468d151c28b04c00002007b610d155e08381c0000003dc6831a2abd1460380020000bad98345364206070000080bf59468d151c28b04c0020203dd6870a2abd1420380000400bada3468a6cc508620000105ee9448c955e48b01c00002037b251232557922c130000082fac15464ccec4580e0000101eeb448c955e48b01c0800003dd751232557922c070200800fa8a6565471278070000000174174aca8ca4c826000010035d08acaac24c40e0000001f522989999d49c01c00100005c7422b2ab09310380000407baed444cc4cc4c80e0009001f5c2c2ca8e24c80e0000001afba885951c49904c08000035025a5941e49981c0000002ef7050b32bb1320580020006a2e94165061266070200000bf534685951c49904c08200006b0591a2b3a5160980000407d4d91a0b3a1064380000005fae1232d53522c0e0200000f74364682ce84192c0000101ee768d1965151460a82000407d4d91a0b3a1064380000006f70b232ce392ac0e0200000bbc364682ce84190e000800177b309196a9a9160681040007ba196b4167020c870000080e352660cd41d48381c0800803dd6196b4167020c950008080bf5b28d196a189160984040406bebb0d41183221870000080bbdb4331455e28c0341000203dd6bb8c41484205950000082175368c6289b31321881001010d698ee415632808e00000801bda7395055c08423400202005ca5d1d441a42503161010101a8ad9b420a4c14646800004171ad6739505588a026400202105d6cb4688b28c69c0c4088080b5e7175406c0940c380000406f5bc1b322a6a5080e0800101bd37115a86b51460380000415f939468d330a6a104c200020aee4545c873a5460380000405ddd10b50b6aac4070200000f75b462d42da8a105410002037b8e04b9157528c070400080bb90cd70ad2a5280e04000003ea74ac855d0838380800003eaf9c0d70aaea5180e1c00001bda7115a86b51460382000405df138466a8ea5182a0800101f52ecb8465a8624582c1c001017e9a847485b95320380000415deda19ca1ad45081a08001002eb6d18c50b6a264310200202bf26e873266951420584000410fa921dc62ae2560580800101bd2eb81d45dc724601c1c0010177a69c2535371270190200202fafd5ca34699853508388c001057e0644e9cea4e81600000017eb8485b54d4990380800003ea41d13a5395380380000406beca242daa724c8260400401afb8ca9835849881c00100035f7194b0ab09310381000005decc242daa6a4c81a0410001eebb115386b89380380021006bf10742ea8e24e80e0400401afb251216d539264130208200bf088c74e74a740b00000001f51918e1ae94e02c0008001afa2531d29ac9901c0800003dd6d18c70a6a264150208000f7106c2eace24e00e0400001afd8885d51c49d01c0800003ebae10b2a389320b01000007d71fa885951c49901c98000035e4154b72c79580381000006f711942ccae94e00e0808001bda7114b8ab89380382020005dcb22979495294070200000f73c41d0baa3893a0387000007b8d6352ca92a5082a0808001f566ca342ca8e24c82c1c08001eea1d2a59a149901c00002006f68b0bd117522c130200200f75b5e2a08a108165400002087d482e9d15712b01c0400080bf537110da9b89381c010010151889538f3a90a4380000007b8d06265c79294070200000f753704e34c45012600001017eb28d112e389160982000400d4e4238eba1084380000005de8aa165e76284070200000e3522d8a3cd4419260008001bd33510a2e3454609810400061e9a85718732108b0000080bf1b4285975e8a102c10002035f4d82a8f341064580020005f8da0cc8bad4518160808001c6b4dc228c351064980022007bbd94688971c48b06500202037a1da51722ca101c00000035fb090a2eb45560381000007b9876945c8b284070000080f75da885171a2a301c0802003ea2a6617a56a101c00000035f750ca2e44d420981000007b8e16145c68a8c070200000f750ed28b9165080e0400001c6a7511461a88324c0800003eaa9d4428b8d1518261c00001f5341791722aa301c0000203ea452d42f4a9460381000000bada3388b911458620800101bda4532a2f351460582000407b8866c45e8aab00e0200000d7d360aa3cd0419160400001f55ce06545c6aa8c0b0e00000bbd61eb1176228c0a41000203dd61b845186a20c990400080fadf8ea2145c68a8c1a4600080bf072a25e95234070000000bbdc2444baea458160400001eea1da897a648c01c00100035f6512225d7922c130208000fa8a9c25e95a30070000000f71a3344b90a518260400001afd8588971c48b01c0800003dd43b512f4c91803810000071a9a0291e7528c930200000dea3a89112ebc9160987000007d4d09e25c86a8c070200000171b467096a268c0c41010003dcc35ac2ec39420380000407d53c1330bb2b5080e080010177c19aa17a54a501c00100007c6e06a85d7528c230404000dee61ea617654a101c00202035e76a0b50b5335280e0809001f52296a17a54a301c0000203ea703542eba9460381000007baed4350b50b5080e04010003ea703542eba9461301000405dc866a85e95294070200000f71a09523af25180e0400001f57ce06a85d7528c071600000fad61daa17a14a101c1000203d1a9a0291e7528c950400080d79a9ea1a85a85a84131c00080bbdc1330bb2b50816000800177b826617656a102c08000035e6ea1985a89a84130404000fa9432a6175d2a301c0820003ea4558c2f3a5460381000007b8d0b185d78a8c070200000fab44654c2eba546038b000007d5dd4330b5135080e04100017e76e0cc2d44d420981040006bd53750cc2d44d42098e020007d53a13d0bb0b5080e08001003e3703542eba9461182020000f8dd417a16a2aa308c1012003dc4354e2e4a54a0700000407d51a1434b8f1518320800101eea1da717264a102c00100035ee512165a6aac41902080001ae61ea617654a106400202035e682d52e4c9460980000400d48a5ac5c9528c1302000001762298b171d4a30641000203dc433562e4a94a07010000071a9d02b1a7420c8e0200000deea683152e3c9460593000000f6b0ed58b90a50832080010037a2a6717256a104c0800003eb5cc5074a08181c00000035f6b98a0e941030380020006bedd194192820e070200000bf337465064a08381c1010003dce3b4a0f141030380000407baecc52a3a545080e0008401c57a6a0aac14d030981001005facb7085171a2a304c0820803e1726616202a3a1c0000003ea464cc2eca5460380020007d6dc1945c89a84160200000d79ba86517226a105410100035e6858c2ebc5460381000006f4a19530bae95180e0410001eeb0da5079a08381c08000037b4d23151d6a28c070404000f75875b1071a0832540820003eace9ed283cd040c0e4c00001f55a9b8428b8d15182c1c08001c694222479c28ba1c0000202fca0a8d91e70a2c070008080d7d989a83ad041c0e0400001afa682728eb51460381040007a2d9710832d045c2a08001002e46518c5196a22c310808080c3d93115561a88322c08008028cacb888a30d441916101010035b59d1076208423808000028da867295e952808d04040001bd87495075a08323408200030aee988aab0d44190e2c00001a85acb888a30d44191c1c08001afd21d420e35550468200040715498db1071a0832a420202038aa43ad8838d0419321010100353ac3ad8838d04191c4c00101f5cecb7071172228b06918108007daa318721081a2c0000002fdb0463ae4a51a0700020000fa884ab5e7528c160200000fad3412a475e4a305808200035ef43530e909510381000005f9914e4e3c625600e08080003eb690148ebc9464382020005de99aa21a7420e070200000d42f690148ebc9464387000005df138446b8ea5182a0808001f54ecb835232624582c1c0800177d702548eba9460682020000fa868cb5e94a30160200000bf6214c6b8e55581c0400001f52b0a8d91e70a2c070e00000bbda1e2ad7214a10941010002ef491a535a6a28c150404000faf46d04a91d7928c164a04000faa242b8c75d8a303410100007c53a3295d64ca8c05858100005d499aa21a7420e0d0208000fadc69c2535a6a28c0e2604000faa3beba888971c48b01c3b80003dc41ad4af429460380000405f93153323c6b5080e001010177a292a479d4a301c0800002ef4e04a91d7528c0d0208000bc63486a07a14a3a5410002035e69a433335155182a0808401ee771ad40d40d404381001006f72232a6175d2a301c10402006f6e66a81d812808d04040001b9d4850b4e041d0e0400001ee59ca7281e612a0870e00000de93412a475e4a301c0820003ead1381aa175d4a301c7010003dce906b32b5165180e0808401c5da90148ebc9464381001006bda3291948eb8916038e000405f91270aa469d2a304c1010803dc99a690cccd455460b0b021006f4ac1530bae95180e041000177c0aa6479caab01c0800003ea7054c2eba5460381000007d72382a6175d2a301c38000037b883a991d7528c070404000d79985a6169a2a305408200007c8d20ea6475d4a30583810002fc60ab185e74a8c070208000de9942c6175e2a301c0820003eaf2232a6175d2a301c7010002fc6d23191a6aa8c0704040001f2e6e22991d7528c460e04000f762f4c2985a6aaa4160e04000faf571fa86616a26a101ce130002fda9c09523aea518160808401f54c346caf435420382000400f94a11123ce145d0e0800101ee654151b23ce14580e38001017e383254af4a94a0702020005f8da09d234d55180e08080017e5cdc09523aea5181c1c080017e54878a95a86a84230404200d79a682548ebc9460982021000d5734d04a91d7928c320e04200dc294e5440eba1464584040407d5a30e06a85d7528c0d1c08080c393a90a169c083a3408200030abeb3116569a0832385810003ea7ef9606a85d7528c071670000bc69a90148ebc9464581041007d51b49a1d9998b28c1c0e08080defd542cd0eccd44d4207311c0405de0a8cd197622c0700000801aa83232d71d28b05400202035f6c2550d3c1070381000007d69a09523af25182c0410001ee56cc530d321030a82000405dc90c95ab92a5281a0808001a8a6c88079d4832380800003ea7e10d58baea5180e2c00001ee5653a201c7120c990808080e2b866a9869c0852680800803517e94e88071c48323898002005d88aa1c5c74a8c150404000bf60543ab8e55581c0400001f5642b1c75e2ac0580800003ebd115438b8e95180e4c0000035a41b0ead351460a82020007d510553a3aec5181a0808001e8b4ca26ad341064e02020006f7736910dcd3514607130200061ee64284595281870004000bf5944859c9aa9901c08200038d6d78186288205a50008080173b28d0b31351321884040406be8a9986b8f284070004000d7d15330d71e5080e04000003db68ccc3144d321a01040006f4c1542cd8e64c80e0808001a8aea061a20ca161c0800003ea8ea142ce8e54c80e1c00001eeb5dc0c2144540ca82020007d79b28d0b31351320b230200061edae034e51040b1a0010101f576d0e1a726a2841c0808080f42b6bc0c3144102da00100416beba0b94e5134e0260008401af3682e53944d380a82020007d6d9418e9c9a8a307010108030e6d644a72882118d0404000f81af1129aa208467010100037bb9b418e9c9a8a30389810003dd55af088a90840b32101010035b5d0de46588a30380404200
private def guide6_3 : Nat := 0x152e00000820838160580581605808058160e0581605801816058008886400ae00000780781e000002b8078078000a601e0780781e0058160160580581601605800002b8000000000780001e00001e078000000000000ae0000000000078000780000781e00003600001e0781e01e0781e00581601605816016058160160581600524920000492000000000000000028000078480580581601605805816010960001248400000000000004025800258001078004078400121058161058161058160021380000000002e00001e02e000038000000780e00000000000000000000781e02e0000160e058160160580380000000000002e00000b80780001e00002e00000038000000000000000b800000b81e0001e000038000000000000000000000000000000001e0781e02e000000b818208060000e058160580581605801900000000000000000000000000000000000000000000000000000000000000e80002b80000000000000000000000000000000000000a0000007800000000000000000000000d800029805816010000000000000000000000000000000000000100000000000001000000004ae0010ae100010000000000000000000010000000040010100040000000000107800407840101e10001000000008282000820000004000000010821010004160580108208206383800000060000000960009600002038b800000063800e000000e0000000060e2e0000160058058
private def word6_4 : Nat := 0xf70d256d12d234070000000fabd444d985a5080e0000101f5b8455c25a458160000001ee3854dd31a5280e0000001eeba889b84b48c01c0800003eb448abc4b48b01c0000003eae8d0a6a175420380000407d44d6268975160380000000facc2268961074380000007d609ac2ea2ea2c070004000fae122ae92d22c0700000001aca3445c45c4584600001003e2ee8823184251a0000001af270a9ba634a501c0000203dd6ea226e12d230070200200de9a354d18f28c070000000bf51ad89a25c4580e040000037a70755463aa31140010002fd6e0e288971160381000007bacd438a225c4581c040800035174a5985a518260000001f5d44a5985a518160000001eea2e94b30b4a302c0010003eba888b30b4a302c00000037ba888b30b4a302c0000002fd7511166169460580020007d751296a169160580000007d45d296a169160580000007ba8ba52d42d22c0b0200000dee16c2d42d22c0b0000000d7dc2d85a85a458160400001f5236a9a31d5180e0000001f5635b0c4cb48c01c08000037a68d53463ca301c0000003dcc44e5a5979520381000007d49c1d5518ea8c070004000fabba870c4cb48c0380810002fc46b13463aab01c0000003dc683336a1694a0381000005f8d19370c69580580000000b9d99a20b2c2160b0200000de9383aaa31d518160008001ee728cd1859694a0381100007d43d2aa6175420380000007d5d19a90b2d284070200000fae15c3132d230070000000f75d4386265a4600e0400001f578570c4cb48c01c0800003eac5ce189969180381000007ba9c1d9518d28c070200000fae4f50e189969180399000007d684f485975420380000007bad19a90b2d2840702000001bd0f4aa985d508320400001afa707654634a302c08000037a53a3352165a5081634000017e2338aa31d558160000001f57466544cb8a101c0800003dc42d5dc63ca501c00000037ac54e195979180381000007d49c1d5518ea8c070004000fabba870c4cb48c0380810002fc44795463aab02c0000002fc682f2899714a0581000005f8911e5518eaac0b0004000bf7b4670c4cb48c02d0010003ea2e68cacb48c01c0000003eae8cca89971420381000006f454e195979180380000007baea1c3132d230070200000deb15386565e4600e0400001f562e70c4cb48c01c08000007d4e0eaa8c75462181000007d727a870c4cb48c01cc800003dd417944cb8a501c00000005d68ce189969181181000007ba3191ba1691a0380000005de87a15542ea840d0004000d7d98545d85a4580e0400001eeb68cca89971420384020007d684e199975180380000006be8a9c32b2f230070004000bf5b8386265a4600e0400001ee3750e1899691803840200061654c115979110380000005f8d05e5132e294070004000a3597304265a4440e04000002e368ce189969181184020005fb056166175560380000007d7114a6a475460580000007d6616c2d42d22c0b0004000fad04e4d48ea8c0b0000000f75d4445985a518160000101f014bc8a91851d160000001bd231353523aa302c00100005d41b726a461464580000407babd4445985a518160008801f5a09d5a91a518160000001f59a894b50b48b02c0000203eb85b0b50b48b02c0000003dd70b616a169160581000006f6616c2d42d22c0b0000080d79c0995a91a558160400001eeaf0b616a169160581002007d7511366169420980000007bb114b6a4694a0580000007baea226cc2d2840b0004000fad0a66cc2ea840b0000000f75d444d985a5081604000003506dcda91a501160000001afb8295b30baa103400100005d41b736a469404581000007b8dd444d985a508162008001f5346a9a9195180e000000177d82b0b30baab01c0800003eb48c53523aa301c0000003ea6918a6a475460381000007d49c1d5548ca8c070004000fad985b0b50b48b0380810003eb41393523aa301c0000003ea682726a475460381000005f99c2c4d48eaa4070000080fa974199b50b4a503808002006ba971052308322c00000005f853a26a461564581000000d650744d48ea0c8b0004000d7d231353523aa30380810002fc6918a6a475460580000407d4ba4629a91d5180e0400801f524e0eaaa465460380022007d4974199b50b4a50380880203ea193ad5234a601c0000003ea682756a469460381000007d587a554c2ea84070000080fae93074d50b48b0380800203dd8272d30bca901c00000035fb04e5a6179520381000007d7616c2d42d22c070200000bf70f68a985d548160400001eea7074d5234a301c0800003ebd6c2d85a85a4580e6400001ee7027ad30bca901c00002035fb02656a469560381000007d7383356985a5481c0400101f5cf0b616a1691603810020061f6644b548d2a08b0200000fa9a09d5a91a518160400001ee54e04cad48d2ac0b1a00000fa961e95530baa101c4000203ea89c1d3548d28c071000080dee46616c2d42d22c0b3800080faea216d42d284070000000fabd444d985a5080e0400001eeba885b50b4a101c0010003dcf114b6a4694a0381000007d5dd444d985a5081c04080018506e8da91a5810e0000001af301a9bb0b4b501c00100030ac1b736a469404381000007b9c815cd985d5481c0408001f574299b30baa101c0800003eaf511366169420381000006bf1c2c2d48d2ac070200000fae2f511366169420399000000d5836e6d48d2808b0200000bf1b8295b30baa101c4010003eaeea226cc2d284070220000b83a40cda91a529160400001c555836e6d48d2808d1600000faa27074d5234a301c4010002fd8aba889b30b4a102ce010003eb8529d3234a102c0000003dd46ad1a6469460581000006f704e9a6475460580000000de8c9d34c8ea8c190200000bbec294e991a5081600080002ea46ad1a6469460d01020007b83d91a64694a0580000007d48d5a34c8d28c0b0200000fa8c9d34c8ea8c0b0000000fa91ab46991a518160400001bd23274d323aa302c0800002fc43d91a64694a0581000005f8e15a34c8d28c0b0200000defa46ad1a6469460599000007b815aba64794a0580000007d5e08d74c8ea840b0200000f710764e991a52816000800035786a53a6469420d01020005f86463a6475520580000000d58d4a74c8d284130200000bf31918e991d548160400001ee60ec9d3234a502c0800003eaf3055a6469420581000007d7963529d3234a102c9800003eb8646ba6475420580020007d58c8d74c8ea840b02000001abc3529d3234a10680810003ebb0c8d74c8ea840b1004000f73056ae991e528160400001bd78235d323aa102c08000037a8b191ae991d508162c00001eea41d93a64694a0588020007d5ecc156991a50816200800177f9e1a94e991a508166408001eeac747191a5280e0000001afc1ec8d3234a501c0010003ea68d9166469460381000007d4dc2d45991a5181c0408001f5a13c7191d5180e00000017eb4278e323aa301c0010003dd6e07266465460381000007d69d41a999195181c04080017e34278e323aa302c0800002fd6d09e38c8ea8c071004000bf5a46e9991d518160400001bd641b7266479460388020007d5eb8155991a5080e2008001f568d1b22cc8d28c0b1a00000d7e6ae16a2cc8d28c0b3804000f70a8c6cc8f2a4070000000bbec118d991d5480e0008001f57a829b3234a101c0800003eaeea0a6cc8d284160204000f731518d991e5480e0400001ee7b046366475520701020007d59c454d991a5281c0408001ee348c9b3234a501c0800003ddb9c454d991a5280e2c00001f576e05366469420701020007bbeb75053664694203d8020007b9da11cd991d5081c0408001bd62a35b323ca101c0800003eae847366475420381000007d5174239b323aa101c5800003eaeea0a6cc8d2840e0204000fabb7029b3234a10380810003ddf5ba829b3234a101dc010002fcad08e6cc8ea84071004000d79d48c9b3234a501c40100035f4ad88a9b3234a502d6010002ef72d7029b3234a102ce0100037bee8b6a0a6cc8d2840be034000de87694548f284070000000f75c2b28a9195180e0400001bd61da51523ca101c0000203eb4ea194548ca8c0e0200080fae1594548ca8c070000000fa9d4328a9195180e0400001f53856515232a301c0800003ea6e0ca2a465460381000007d753a86515232a301cc8000037a2ac59b23ca101c0000003eac654b36475420381000007ba662a26c8d234070004000fabb85a595234a10380810003eb82709b23a8b01c0000003dd750e12a469160381000006bf605ca548d2ac070200000faeb8384a91a4580e0400001f5eb6a1c2548d22c0732000001f08ac2ce2eaac130000000fa89ac2d52d22c0700000001ac13585aa5a458260008001f5164a5ac5a4580e00000017eb4688b30b4a304c0000202fc2c88b38b4ab02c0000002fd289316a969160580020005fad9822ca2c20e0b0000080bf594688b88b88b04c0080203eb4498b54b48b01c0000003eae8d0d6a169420980000407d44b616b169160380000000ba89ac2d52d22c130200000f75a0cd5a85a5181600001017eb4498b54b48b02c0800002fd5d1a22e22e22c130200400fad1a26cc2d2841300000001ad9826ca2c206070000000bf5a342da85a508260008001f5a14cd9a5c5080e00000017eb4689b30b4a104c0800003eb6219b34b08182c0000002fc683336a1694a0580020005fad9826ca2c2060b0200000bf534689b84b48c04c0880003dc292a39a34ab01c00000035f7505471465160980000407d452ec2b469460380000000badc428e28c20c870004000175a7051c5184190e0000101ee8e0d4c6a969520380024007d46b4c29c69420380000000d58d698538d284130200000bf02a98e68eaac070000000bbe19330c71d5480e0008001f520ea635634a301c0800003ddaea198538d284072004000f7114951cd1a5580e0000101f53813635634a301c0800003dd76a0a8e28ca2c0702008001a8b25cd12d22c130000000fa9a354d48ca8c15000000017e115859c5d5582a0400001bd346a9a9195180e0000001afba0b0b54b48b01c0800002ee4e0eaaa465460a80020006bedd4386265a460261008001bd22dc9a9195180e00000017ea2c94b58b48b01c0800003dc48d626a465560a80000405f95a3445985a518261000100353ab8829184191a0000001af62c68c2cb4ae03408000005d4bb620b461084680020005fae164a5ac5a4580e04400002ea6c7505a308323400002035ea89aa2cd2d28c0b0800080bb92707555232a306400108035f6dd4386265a460261008801ee0e4a6ac5a4680e0000001bdc3494b54b48b01c0800002fcc3b4c8b169420380000406f5dd4332265a508260400401f512b86ac5a4580e0000001afba870c4cb48c0540800002ef86b616a169160381000006be87ac3152d230070200000bbd383a6a91a5182a0400001f535ea1c3132d230150e00000bf3a13d2165d5080e0000101afb4478c54b48b01c0800002fc9d19a90b2d284130800080bf0b216d62d2a4070000000f73a344d985a5082a04000017ea1da6458b4a101c00100006aecc1365161030381000005fada342da85a508261008001f514bb22c5a5180e0000001bd38176454b4a301c0010002fc452ec8b169460381000006f4ea0bd22a5a5180e0480001bd74299b34b8a101c0800002fcc552b67171420381000007bb11ac2d48d2ac160200000faaae8d1366169420a8700000519d8866cd2c2060d0200000bf534199b50b4a502c20100035ea87aa90d2d2840b0804000f7634685a91a5581c040000185a9d9826ca2c2060d0e00000bbb27074d5234a30642010003eaabb4689b84b48c0703810002fc292a39a34ab01c0000002fc4525473469560381000000dd878a9628eaa4150000080d7d3a82a38a328b04c08008006f83394b1475504380020005f88a5d8568d28c070200000e36b41ca396348321c2010003dd587699162d284070004200f7520ea635634a301c0800803ea73a0bd22a5a5180e04804017e05332cd1d5581a000000177c326618e3aa901c00100035e41ccca9c694a0381000006bedd4330a71a5082610080017e635a614e34a101c0800002fd41b4c6b469460381000007d5e6298558d2841502000001ad2c6b4c29c69420a87000005f882a98e68eaac070200000bbdc326618e3aa902c2010003dd8e2199538d294070804000de9a4631ab1a5180e0400001bd5ce2298d58d28c071a00000bf3b706614e34a101c09000035eb1ba86614e34a105470100035f694f412c61064380000407d4dc0bb22a5a5181c00081017e2297615a34a301c0800003eb48c4d8d58d28c0e0204000e35b4e6204e34a021c0800803dc75a0bd22a5a5180e1080101ee44525473469560384000407b8864d9568d294070200000de9a09d1ab1a5180e0400001bd5ce04d8d58d28c071a00000f7661e36546348d01c2000202ef8dc0a8e28ca2c130200200d7b2aea0a8e28ca2c151c00080bf0722d4a2eaa40d00000001ab0ec5a985a5082a0000101f523357571a5082600000003e23285d84baac04c0800003dc42b9ea63ca502c0000002fc46313b1175580581000007d6919abab8d2841a000400017583568d88b88b06808100037a1d88d88bc8c01c00000005d46ad1b1171160981000007d444e9b3175160380000000fa899a3622ea2c130200000d7b113a6c65e4681604000017ea1d88d88bc8c02c08000035f4d0d1d6469460c81000000d4ac3568d88b88b0643800003dc1a86d98b8a901c0000002fc46313b1175580581000007ba06a1b662e2a4070004000fafc3589d84b48c01c8010003dc216ad98b4ab01c00000005c442d5b3169560981000005f88ca17612eab00b0200000d7e0d436cc5c548160400001afa6868eb234a304c08000006a531ac4ec25a460263400001ee2216ad98b4ab01c0010003dc442d5b3169560381000007b8f10b56cc5a5580e0480001f538652bb0975180388020006bc8662b662d2b00b0200000bf5213c7591d5181604000017ecc8c627622eab00b1a00000f7281e86d88b8a901c40100037b49a1a3ac8d28c131004000179570d627612d230191c04000bf06b19662eaa40b0000000bf1c0b52c45d5581604000017e81ec6588baa902c0010003eba615a9612d22c072004000bf60999632eaa40b0000000d7ec1332c65d5483204000017e7826658cbaa902c0800002fdc3d8cb1175520581000006f59a1a9ab8d284130200000f714f04ccb1975520c87000007d6609d9612ea2c070004000bf1c0b52c45d558160400001f5d30ad4b0969160390020005f83316b1175580580000000b8885ad622eaac19020000017e0ec5ac25a4603200080003e1133ac65d5482600000002e21a87584baac0640800003e16260898b08ba1c0000003eb044e9b3175160380020005df59982232d2229502000001aa8266ad84b48b04c20100006fab11111179194681000006f560f456c25a4601610080017754e15176469460c84020007d6ad7088b88b88b0349800003ea559a888b88b88b0703810003ea0d6a53a34a301c00000037b30ad4b0969160380020007d4835a94e8d28c070200000d7dd856a584b48b04c0840002fc41b5467469460381000007d75c2d51c25a4580e042000177503d8cb1175520682020006f4d2328cd8d28c070200000deb47115466c6946038d000005f9138551d31a518261008001af2acc2d51c25a4582a3808001eed4646c66c65460384020007ba868d98d8f284070200000dc3b9110171850d0e0400001bd688c8d8cd8ca8c071a00000f76a1d2a52a3ca101c2010002fc65c0a8ca8ca8c130210000d7bcaea0a8ca8ca8c151c04000de895ad612d22c0700000001bd12b5ac25a4582a0400001f5c2c44c75a460260000001ee2354e539a5280e0000001eeba870952348b01c0800003e0e50d139869194381000005fada3344c71a4600e0800101bd0ed28a91e5080e0000001eeba86515232a301c0800003eb58c51523aa101c0000003eaf314a2a475420380000407b9cb994430caa2070200000bf5b466614e34a101c1000203eb42661ce3aa101c0000003dd68ccc29c69420381000005dee6294548ea840702000001ab3a88a27584210e0400001f545d1998538d284071600000174a584530f2a2070000000fa9a0bc8a91d5180e00001002eb2e6114c328881c08000005cad19c4538ca30230400080bbda0bc8a91d5180e040000177a1ea51523aa108c0800002ef48af288d71460381000007d5ada871152328b08c3800003eb42661ce3aa101c0000002fd704cc95975422300020006becd594132c206070200000bf2b706544cb8a101c1010003e12e44410c61174380000405fac08d8f1af22c070004000bf182a363863c8b01c00202005cacd485530ca22070400080172b352154c328881c10100005c8da3189a91945846082010177b3175052b08321c0800002ee8e04c5538eab00d0404000bbd86bc829584190e0400001c6571b02a9871405282020000de9383aaa31d5188a0410001f5689c1d511ae28c070e00000fab566a1c5112e22c260e04000fae15a34c2d28c130000000f75c2b46985a518260400001f5c13a6985d51816000000177d0278d30baab02c0800003dc70ad1a6169460580020007d49073aa991d518160410001eecd4a6985e528160000001af61a94d30bca502c08000035e73111a61694a0580020005f998c1ca999d5481604100017e330ad1a6169460580020806f7661e95530baa102c1011003dc0ad5d323ca502c0000003dc415aba64794a0581000007b883b274c8d2940b0004000fadd8589d30b4a102c1010003eb8529d3234a101c0000003dcf0a53a6469420981000007b9e16274c2d2840b0200000f730764e991a528160400001ee7856b530b4a102c0800003ebabc2c4e985a508164c00001f5d8235d323aa102c0010003eaf046ba6475420581000007d6ec294e991a5081608080017e660473a6675520581040007b982b574c8f2940b0200000fabc14ae985d5081604000017e45c08e74cceaa40b1600000bf520ec9d3234a502c1010002ef7615ad4c2d2840b0404000f753a41b274c2d2a40b34040001eca464d4cc20c870000000174f48c9a9184190e000800035d3115352b08321c0800003ea660654d42ea8c070208000bf38c644d95a4681600001017ebb314a2a475420380020805fac83344d95a458160400201eea6ea194548ca8c0e0204100fad09c2748ea2c070000000f7415384d91e4580e0008001eeb7070952348b01c0800003ea66a1c2548d22c070404000bbda1384e91d4580e0400001f53064e136475160382020006bf56342548d234070200000f7181eb0952348d01c10100006aa1d444d48c20c870404000faa3ae0e12a46916038b000007bb23350e12a46916039a020007d6409ea6caca2c070000080bf1b41791523aa301c0020202ef682726a475460381000005fa9a09c9a91d5180e04100017eb20cea2a565160381000805fb9b41791523aa301d0020203eba409ea6caca2c0d0400080bf53682f22a47546038804040718ca464d42c20e8e0200000bbeba911352308322c0820002fc4d04e4d48ea8c0b0404000fad5a622a6a561064587000006bdd5352226a46106458e020005df48c644d95a4681604002017ed766294548ea84231004100f73a48d5176469460388020807d4b520cea2a56516058e000400b8b46d05e4548ea8c291c08080de82b4aec8f22c070000000f71c0d4cd91a5280e0008001ee348cab3234a301c0800003dc6e1696548d284070404000175a5095e9184190e04000003e37054b36475421182020007b8d1762ca91a5080e0808001ee348cab3234a301c0800003eaf9c4455995a5180e2c00001f5a4d19176469460382020007bb2370b4b2a46942039a020005fb1c0caca95a5280e0808001ee62e8595334a101c0800002ef48b316a569460381000005f9638195952b4a501c5800002fc68ba1654cd284230404000dee24598b52b4a301c10100006e99b8585952b4a108c7010003dc68ab166c8f2840b0404000faa242b8bb23aa302c10100007c8bb82a59b23aa10a83810003ea65234ad48d22c0b0404000bf5e6e221ad4ad28c2a0e04000bba6741b1654ad2a40b1c04000fae4f9d85a595234a102ce2300005d8ab1bb03c8521c00000035ee1d5362069504381000006f4c98344d95a4580e08080017eb6ea1c2548d22c230804100f4181ab660d2ac930000000d7dd4346145c518260400001a839316c7185610e0000001eea2a74c38b8a301c0800003dc4e0d5b1465560980020006bead4346145c518260410001a82d416c01e561160000001af61ab0c34bcac02c0800003dd0b195b3469520580020006f59cc1aa1b5c508160410001f544e0d5b1465560d00040406bd5ba868c28b8a304c1080203ea0dc9c2ab8a601c0000003dcc6b5385171420381000007ba876a90e2d284070004000debba86a42cb4a104c0820003ea3529c2ab8a101c00000035f750d485969420981000007b98d6a70a2e284070200000f750ed521c5a5080e0400001eec7068d8a3aab0680800003eaabd4352165a508261c0000037a3235c36b8a104c0010003eac646b86d71420381000006bedd4352165a5082a08080003734646b86d71420c82020007d582b570dae2980b0200000bbb213c6c71d560160400001f5458c8d70dae2840b0e00000d7da1daa438b4a10341010003dd89c1a3628eaac1a0204000faaceea1a90b2d2841a0e04000fa874a90ead284070000000fab0e9521d5a5080e0000101f561d2a43ab4a101c08000037b5ea1a90b2d284130400080bbd06b521d5a5180e0400001c6a456a59a348324c0800003eaabd4352165a508261c000017721a3643ab2a501c0010002fc9868d90eaca94070008080bbb0d1b21d595280e04000017e4c346c875654a0382000405fb50f1521b5a508160808001f5d5ea1a90b2d284072008080dee23276436b2a301c1010002fd414ec87675460381000005dd909e9638eaa40b0200000fae4464ec86d6546038b000006f7106b521d5a5181608080017eb08cd4b1c69520982020006bcad750d48596942098e020006bd30d1b21d595281a0800101c665a165823c8522c08000037a530d6b21a5e5080e2c00001ee36076a90e2d284071004100a3285e0a58a3aa822c1010003dc56b58ca434b4a102c7010002fd6138352c71a548262008201af2b57a86a42cb4a10647020203ea1d2b42ab8a101c00000006ac3a5685571420981000000de835ad0aae28c130200000
private def guide6_4 : Nat := 0x540000160580581600581601605816005816016058160160581600581601605816016058160000016058016058058058160058160160160580160580580581600000160580160580581601605816005816016058058160580160580581601605816000000000000000160058160160160580160580580581601605801605805805816016058019200000000006298a0058160160580581605801605805816016058160160581600581601605805816058058160580040000000000000000000000058160160580581600581601605805816000000000000000000000000000000008e800000058160160581601605816005816016058160160581600400000000000000000000000000000868016016058058160160580160160580581601605804000000001aa0000062810581610581610581604160584160584160580040000000000000000000000000000000000000000000001605805816016058000000000000000000000000000000000000000000000000000000000000000000000000000001605805816058058160580100000000000000000000000000000000000000000000000000016016058058160100000000000000001000000000000010000000063a08e8101000105816105816004a28a000000000000360000a000000000000360000a0160160580581601605801e04000000000000000000000000000000000000000000000000000000000000000000000660000016016058058160000000000000000000000000000000000000000018e0000000000000000000000000000000000000000000000000000000000000000000000000000660082000182016058160160581600400000000000000000000000000000000000000000000000000000000000000000000001980000000000ba000001605805520000072000000a9000000000000010000000019810720001521058160045858055200058058058160058160580581601605816005816058058160160581600c84002a8000aa016058000000000000e800000000000000160058160160581601605805816058016058058160580581601605816012489200000248000000000000628105816058416058416058160416058161058161058160580054002480000003200000120000000000000000000000000000005816016058160160581600c8540000000000000000000000000000000000000400000000000004000000010004040004160584160584160580540d83200d8000920a150581614160580054002480000003200000120000000000000000000000000000024892000000320000248000000000000000032320003200000001605803a0000c80000160160581600c85161600
private def word6_5 : Nat := 0x3ea35b1c28b8b102c0000002fd7e16385171520c80000017bbe16385171520580000007d70b1366169420380000007d66a226cc2d2841500000021aeb056ca2c206070000000175d60ad945840c0e0000101ee9a0b1b28baa9034000000bdd2682c6ca2eaa40d0000082fa8d6c2d42d22c070000000bf682c6ca2eaa4070000000facc2d85a85a4580e0000101f5d44a5c45c458260000001f5d44a5c45c458160000001f59a894b88b88b02c0000203eae898ea8c68c02c00000007d740e9b1175162181000006a1e151161891ac380000007baea252e22e22c070200000c2bba222c312218700000001f5d03a6c45d458860400001c6aee888b0c48861c0000203eb66a252e22e22c0e0200080f761256d12d2340700000001741a4ada25a4682a0000005ee1a4ada25a4680e0000001f5835b1b44b48c034000000bea35b1b44b48c01c0000003dd46b6368969180380020005f8656366175520380000007d6615c3542d22c070004000faea1c5112e22c070000000f707255512f234070000000f751ad89a25c4580e0400001bd0ed8a225e4600e0000001eeba871444b88b01c0800003eb4479444ba8b01c0000003eb288f288975160680000017b8392aa89791a0380000005fad1264d12ea2c070200000fac0f4aaa25d4601a0000005f537510a68971460681000010d45d2a68971160980000007d7511a6898d180580000007d6893268975160580000007d6ea214d12e28c190000002fa8d614e12e2cc070000000f75d4429c25c5582a0000005f51ac29c25c598160000001eeba885384b8ab064000000bea3195394b8b301c0000003dd7512a70971160981000007d4632a72971660580000007baea254e12e22c0b0200000fad1acc9c25c458160000005eea3599384b88b02c0800003dd6ea254e12e22c0d0200002faba3531331230070000000f751ad89a25c4580e0400001f5784aaa2634600e0000001eeba871444b88b01c0800003eac5b8c4cc48c01c0000002fd6893268975160381000007b9b1a951132aac0d0000002fa9b4685344b8a3034080000b5e1c86d44b4ae01c00000035f46b0a70971660381000007ba07a1b512d2b0070000002d7eba885384b8ab054080000b8d9c06d44b4a881c00000035fb08cd88969560381000007ba07a99112d2940d0000002f759a866444b4a3034080000bdd8172d50b4ab01c0000003dd740e5a8969160381000000de8c6c4ec2eacc1302000001f5cc4aac25d460860400001eeae8d6444c48b01c0800003ebd6d0589d25d4580e4c00001afd8172d50b4ab01c08000007d73162949751821810000051abb8591131221870200000faf3b40e5a8969160399000007d58a5d913312780d0000002d7ec1bb222624680e040000177ae86cc8a989620681000017d751acc9c25c4581a0400005eeac5ba444c48b01c0800003ea561acc9c25c4580e2c00001ee2d8d4c88989560681000017d57d7512a709711606b1000017d7512a70971160980000007d7512a70971160580000007bb510a70971560980000007d70b5470969160580000007d5e15195989180380000007baea226e12d230070200000fabc2a32b31230070000000f75d444dc25a4600e0400001bd0ec2ac25e5a00e0000001afda885384b8ab01c08000037a1d85584bcb401c0000003dd70b5470969160381000007d7092a68975160380000000d60d254d12ea2c150000002fae1622cc2d28c070000000facd4445985a5181a00000057ec2429a25d5580e0000001f5ba885344b8a3054000000beb4485344bab301c0000003eb68d0a68971460680000017d68cd585969420580000007bb04e585971520580000007baea1c3132d2300b0004000fadc1c5132ea30130000000fa87a554c2ea840b0000000fabb838a265d460160400001f5a3352165a508160000001f5d4386265a460260000001eecc446985a528160000001f57a870c4cb48c02c0800002fd8270c2cbaac01c0000003dd750e189969180980020007b83529a61794a0580000005f9e09c30b2eab00b0200000d7ecc4a6985a528160008001f57750e189969180d01020007d684e185975680580000007baea1c3132d2300b0004000faea226cc2d284070000000fad99aa0b2c206070000000f75a3356165a5080e0000101f519586565d4600e0000001eea35b0c4cb48c01c0010003dc2272d2cbca901c0000003dd304e585971520380000407ba089cb4b2f2a4070004000faeba870c4cb48c0380010203eb4299b30baa101c00000035fa83336a1694a0380020005fb40e2a5975520580000005fadc1c5132ea30070000080bf07ab58c32aa4070000000fab1ad8a165c5880e04000017e7988d530caa902c0000202fcf40e2a5975520581000007b9db838a265d4601c0400101f5d2b28265840c0e0000001eeb466a42cb4a101c0000203eb9895530baa101c0000003eaf0f2aa5971420381000007d68cd485969420380000006143b11a618960c380000007d5d19a90b2d284070200000bf609c30b2eab0070000000f75d4386265a4600e0008001ee0d46758664680e00000017e78270c2cbaac01c0800003dd33119aa1891a0380020007d5dd4386265a4601c0408001eea13c6165c5280e0000001eeb466a42cb4a101c0010003eb85acb50c48b04c0000003ea2e94b50b48b02c0000003dd751196a189160580000407d751296a169160580000007d7070d6a1a9420980000007d7510a7618d320580000007d5d0e1ad4312c40b0000080fae063ad43528c070000000fa9c0c75a86a518260400001bd14c69d866598160000001f53418eb50c4b302c0000203dd7511a76199160581000007d4da0c75a862598340400101f5c0c75a86a518160000001eeb4686b50b4a102c0800003eba885b50c49902c0000003eb858cb50c48b02c0000003dd751196a189160581000007d5e129a9989180580000007d5ea1c3132d2300b0200000f74631b542d2a40b0000000fabd4332265a508160400001eec0bb2265a5280e00000002e2317644cb4a504c0800003dcf02ec899694a0581000006bf6623b54312a40b0200000f77636b2a662468160400001eef88c5d9132d2940b2600000f7605d9132d2940b0000000f75d4332265a508160400001ee8c6a6a85a468160000001ee63474c4cb48d02c0800003eb8570c4cb48c01c0000003dd750e189969180981000007d5e15c3132d2300b0200000d7ecc4a6a85a468160400001eeaf094d4cc48c02c0800003ebabd4386265a460164c00001f5c2b86265a460160000001eeba870c4cb48c02c0800003eae8d4c4cc48c01c0000003eac6b6189969180381000007d5d1a989989180380000005f9899c5532eaa40b0200000fab784a6a6624600e0000101f57750e189969180701000405f98d4a89995520380000007baea216d42d284070200000fad621b942d284070000000f73c3c2ac65c5480e0400001eeb9886d50b4a101c0000202fcf40cab1975520581000007d5dd4332265a5081c0400101af10b96a65a5700e0000001ee38172c4cb4ac01c00002035fb40e5a9969520381000007d74d0396a65a5482c0400101f5631b14acbab401c08000007d7311daa1a9422181000006bf31b591331234070200000fa94fe16295975180393000006bd885cb532d2b8070200000fab38172c4cb4ac0380800203eb9e623b54312a40e0200080d7d746b226625880e0400001ee39e81cb532d2a4071600000fae6c6d644cc48d0380800203ddf19a072d4cb4a901ec000202ee217958cbaae02c0000003dc702ec899694a0380000405df68195632eaa40b0200000faeba86644cb4a10380800202fcf033ab1975580581000007bae621b542d284070200000d7e6353226625480e0400001f5c5e1e55632ea30073200000f746353542d234070000000fabd4332265a5080e0400001f5c2b86265a4600e0000001eeba870c4cb48c01c0800003eaf0ae189969180381000006bf662335431234070200000f75784a6a6624600e0400001f5c9ea1c3132d230073200000f7605d9132d294070000000f75a3386265a4600e040000035174a5a85a458260000001f513585aa5a4580e0000001afba88cb50c48b04c0000203ea2c94b58b48b01c0000003eb68d0a68971460380000087d46b0a70971660380000007bb6a214e12e2ac0700000101f69414e12c20e870000000fa91ac29c25c5980e0000101ee9a0a5384baab034000000bdc76a214e12e2ac070000090fa8c654e52e2cc070000000d7dd44a9c25c458260400001f510ea9cc5d5980e0000001f523195394b8b301c0000202fd44daa70975160381000007d74d44a9c25c4580e40001017ea3199394b8ab034000000bdd46b3270971160381000007baed44a9c25c4580e0400021f5a2435ac5a5880e0000001f574686b50b4a101c0000043eb858cb50c48b01c00000035f751196a189160981000007d68d0b6a16942098000000616cc0b68169030380000005fad1a16d42d284130000080170b21cd12d2ac130000000fabc2535331230130000000debd4386265a460260400001ee0e5465c5a4680e0000001f5c2c74c58b48b01c08000007d03951951791a0a80000017d77163a62c5a4580e0400021f5c2b86265a4600e0000001afba870c4cb48c04c0800003eaf0ae189969180381000007ba87ac3152d230070200000bf5784a6a662460260400001bd45ea1c3132d230131a00000facc2b86265a4601a0000005eea2c74c58b48b01c0800003dd76a1c3132d230070200010fa87699162d284070000000debd4332265a508260400001f5d444cb8ca5082600000017ec242cf55e5480e0000001bdd87859aab8a101c00000086bac15969908181c00000006bf4e0b35561030380000017d4dd442cd4e14e00e0000105f5174acc4cc4c80e0000001ee82e95989989901c0000203eb28d59c9989901c0000003eb3416335335320380020006f4591335339320380000007d6512267266a64070000080fad1744cc4cc4c84600000043592891339335321180000410f8e62a6a5810a4380000007d488caae9a5298070200000fad3ad8e041c5810e0000005f52e8c5370c29380381000015f8e11a68d8d580380000007b9dc0b4d485a840702000001719a969a20f41c0e04000017eb6e05a6a42d420382020005f988559952d520380000005dee10a6ea86a640b0200000bf462156654b5480e00000043eaf085375435321181000017d44d6229b35320380000000d609ac45366a64130000080ded81c453c6a64070000000facc2b88a74c4c8260008001f59a0b114d9a9902c0000203eb3416229b35320580020007d6ed4388a719460340008101f517468a6cc508160000001ee7468d14d98a102c0000203eb666114c1a9882c0000003eb308ea29c35320580020007d5e82b45366a840b0000080bf5d0568a6cd508540008001eeb7511a29b31420580022007bb511929b29580980000005fb415a31b35520380000007b9ea23253712300b0000080fab16c253852d0070000000f75d4384a70a4e0260400001f512b84a75a470160000001af6c5b094e14b402c0000202eef40e129d691a0581000007b9dd4384a70a4e0160800101f5c13a4c70d4e0160000001eeba87094e149c02c0800003eba88c94dc48c04c0000002fcf03144e98a904c0000003dd7506289b31320981000005f9916289e35580380000007d4e22c51366a700b0200000bbc7818a274c548160008001f5b3506289b31320582020007d58d2929d89180580000007d4d06645372a700b0200000bf3831453b32a40b0000000bf5d0528a6e54c85404000017eac69494ec48c0680010002fccd19c2538d2300b0208000faf22b52b66ad00b0000000f73a3330a71a508160400001f5c2b86274a4e00e0000001f538570c4e949c04c0800003dc70b6189b29380581000005f9839c50bceab00b0200000bb963686274a560160400001f5d4e16c313652700b2600000f7505e8538d2940b0000000f75a3384a71a4601604000017eac69494ec48c0680800003ea8ba3384a71a460162c000017e07656175a5600e0000001ee785a614e34a104c0800003dc2a70c2cbcac01c0000003dc750e185969580381000005fadd4386265a4600e0808001f56f0b0c4cd48c01c0800003dcc8d6189e69580981000005fb2382b0c2cbaac01c9800002fce03154f1aa902c0000002ef44c62a9b35320581000005ddbc0c513a62a4070000080fad9a83144d98990580800203eb487164e1a9c01c0000003dc41ae2a9c39380381000007b8dc1c25385270070004000fab3a87094e149c01c1010002fcdc16229e35520380000405fb5a468a26cd4e00e0800101778e0d294e94a901c0010002fd6583445366a64070208000f746f03144e98a90380010203eb67b818a26cc4c80e080c001ee7444716625600e0000001eeba89494d949c01c0800003dcdd129c9989180380000407d6bd4464a6e24600e0800101a8b03c4a60a4ec0e00000002eba56094c149881c0800002ee58d1131d29580380020007b9dd434616624e00e08080017ec446ac6cd56016000000177ba87d42cd89901c0800002eef111ab1b35580580000405dde2195638eab00b0200000f73fa87542cb8a101c0808003ea257094e949e01c0000003dd70ae129c29380380000405dce81c253a5274070200000bf5ba87094e149c01c1000203dc70ae129c29380381000005f983ac58b8eab0070200000f71b8384a70a4e00e0400001f5ccea1c25385270072600000d7912d84a6ca4f00e0400001ee370ae129c29380381010005f91c438a971d560160800101ee360d094d949d01c0800003dcb1b0684a6ca4e80e2c000017eade16129c29580382000400b957750e129c2938218e000406f4545c95b39420380000000dee08d94b8ea84230000080fabd39a8175840c0e0400001f5b2887589b29320701000407b9e04d9538d294070200000bf3c458b971d5600e0400000356758158c38b021c0800003ea56d438a166c4c80e2c00001eec457226ca5280e0000001eeba88c94dc48c01c0800003dc2a70c2cbcac01c0000002efb04e185975580380020006bf581c3932d2340b0200000bf5ba870c4cb48c01c1010002ee7056185975580381000007b98d6c25379230070200000f7323587271a5600e04000017ec8e0ac30b2eab00726000001f689834b0eaa2070000000175d2b04a61a4440e04000017eb750e189969180382020007b9e22b91365294070200000bbd784a4a7624600e0400001f545ea2325371230071600000f76123255652ac070000000decd4464a8ca518260000005c60e664ab4a5440e000000146b740c941948381c0000202fcc3d192ad29580580000016f64a2464aaca598260000105eec1b84ab0a5600e0000001afba88c95194a304c08000038c23d095694a861c00000028d6e6212842908c380000405dd87a3255a52b00b0200000d7dd448c95594b301c0802003dcf06e12ac29580380000017b9e0dc255852b0070200000d7d7a87094e149c04c080000b7b347412a82940c580000010fad15ea4a90a503160000105afba3a095414a062c08000007d68af5254852818b0400080bf599d8095014a062c080000b5f6dd4464a8ca5182a0800111f5d44aca8ca4c80e00000002e82e95951949904c0000203ea26d5955949901c00000005d46b5c29b29420980020000d5b985655a4206070000080f75cc570ab0a5080e00080017e8e0d5c29b29520980040405f8391e2ad29520580000000d58763c54a5284130000002
private def guide6_5 : Nat := 0x105805816016058016016058058160058058160058058160160580058160160581601605816005805816016058016058058160580160580581605805816058001601605801601605805816005805816016058016016058058160016058058160580160160580581600581601605816016058160058160160581601605816001e1e00000000660058160160580581600581601605801605805816016058000000000000000019866005816016058058160058160580581605801605816016058160160581600000000661980160160160058160160580581600581601605805816000006600580581601605801601605805816005805816016058000000001986600580581601605801605805816058058160580160580581605805816058004e1381384e04e1380160160160160058160160580581600581601605805816016058028a28058058160a28058058160a0160160580581601605801e00000000000000001f8660000000000000000000660058160580581605801605816016058160160581600000000001980000000000000000000006600581601605801605805816016058000000000001980000000000000000000000000000000007e0007e0001980160580581605801605805816058058160580000001f8660000007e198016058058160160580160580581601605800000007e19800000001f87e1980160580581605805816058016058058160580581605800000000028a0000000028a016058058160a0160580581601605805816007800000001980000000019800000000000000000001980160580581601605800000000000000000000660000000000000000006600000000000000000000660058160580581605805816058000000000198000000000000000000019800000001980160580581601605800001980000000000000000066000000000000000001980160160580581600000000000198000000000000000000000000000000000000019800000000000000000660058160160581601605816001e1e1e01616000000000066000000000000000000000000019800000000066000000066198000011805816016058000019806000000000000000000001980000198660178058160160580160585858161616013232000aa016058160058160160160580160581601605805816058016058160160580581605802480581604816058058160160581600581601605805816058032000003a0000000000aa000000058160058160160160580581600581605805816016058160058160580581601605816016058160000000002a800000000580160580581601605816016058160058160160580581605801605805816016058160160581600a28a12058160580581605828058160580581605805816058160160581605800a40000000000000000000000000000000000000001d20002a82a8aa0aa2a8016058160160581601605816000000000000000000000000000000004581d200000002a803a0000e80000aa0aa2a8aa005816016058160160581600000000000000000000000116000000000000000000000000000000000000011600002a800000000000aa00e80003a00002a801605816016058160580581605816004787878148000000000000000000000000000000001200000000000661986600320000160580581605805816058032321161616116161600
private def word6_6 : Nat := 0xfaea0dcd185a700b0000000f77c1ab5985ab0070000000de8bcd59985ad00d00000001f3f8156b30b5608a00001017eb8344b90b5280e0000001eeb8344b90b5281a0000001bdd4189a90b4c80e0000001eec438aa90b4e80e00000017eba871152169901c0800003eba871152169901c0000003dd7078952169d01c0000002fd7078952169d02c00000035fae0e12a42d3a0381000005fae0e12a42d3a0380000005faea1c45485a64070200000f7622b4ec85a94070000000bf1b83c4a90b4e80e0400001eec4569d90b5280e0000001ee37078952169d03408000037b8570952169e01c0000002fc6e0e12a42d3a0381000006f4e15c25485a78070200000bf1b8384a90b4e80e04000017e4cdc1c25485a74071a00000fafc1d46585a64070000000defc1d46585a640b0000000fae09d26585a70070000000f760ab26585ab00b0000000fad19c25585a7007000000017798ab5905aa2070000000174f83a4a90b4e8860000101f5f8455c34b4e00e0000001f5d0155c34b4f0160000001eeb702ab86169c02c0000203eb46c8b96169c02c0000003ea6e05570c2d380581000007d750626a42d320380000007d750e22a42d320380000007d66a1c45485a64070004000f752344d485a740b0000000facd4388a90b4c81600080017e983a4a94b4e80e0000001eeb83c4a90b4e8160000001f5c2b84a90b4f00e0000001afd7070952169d01c0800003eb8570952169e02c00000035fae0e12a42d3a0581000007b9e062aa42d520380000007baea0c4d485a64070200000f7521c59485a74070000000f71c438aa90b4e80e0400001ee37070952169d01c00100006b66a1c45485a64460204000f752344d485a74070000000f71a4689a90b4e80e0400001ee8e8d115216a901c0010003dd7ea1c45485a64070300000f7622b4ec85a94070000000bf1983a4a94b4e80e0400001eec4569d90b5280e00000002e37078952169d10c0800003eb8570952169e01c0000003dc6e0e12a42d3a0381000007d4e15c25485a78070200000fa9d4384a90b4f00e0400001ee37070952169d01c0800003ddd1b8384a90b4e80f0c000017738570952169e10c0800003dc6e0e12a42d3a0381000000b9337070952169d10c6800003eac29499696b401c0000003dd704e932c2d380381000007d5852932d2d680580000007bae09d26585a700b0200000bf7c23465a5aa40b0000000faed03a8cb4b4c80e0400001f5b8768cb0b5880e0000001f5da075196969902c08000037b488d39716b401c0000003ea6e0d132c2d380381000000f8cd0344cb4b4f08c0408001f5a4669cb0b5a00e0000001f5348ca396169e01c0800003ebe3835465a5ac4078004000
private def guide6_6 : Nat := 0x416016058058160058058160160580160160580581600160580581605805816058016016058058160058160160581601605816001e1e07878000198198016058058160160580160580581601605800000006619819866005816016058058160058160580581605805816058004e1381384e005805805801605805816016058028a016016058280580581601605801e0787878000001f866066198000000660661986600581605805816058058160580000660661980000000198198660058160160580581600001981986600000000000007e0001981986619801605805816058058160580000002800000a0160580581601605801e07878058581616160585858161616010580581601605801605805816058058160580160580581605805816058000000016058160160581600581601605816016058160058160580581605816016058160580000000058160580160580580581600581605805816016058160000016058016058058160160581600581601605805816058028a016058058160a0160581601605816016058160580078787810000000006619866000000000000019866005816058058160580581605800000000000019866198000000000000000001f8000198661980160581601605816058058160581600400000198660000000066198660058160160581601605816010360000360000a10581605841605816004787811616161161616116161600
private def word6_7 : Nat := 0xbf30f42ab2545281a0000005afa198999115a80e0000001ee7a83133222ab01c000000a8dab3103222a861c0000003eae8662664556222800000171b56620644550e180000000d66a2545c68a2c450000002
private def guide6_7 : Nat := 0x8880007828a0160582805816016058058160058160881616160585820585858161605858580616160088800001e01e0780781e0058160580581605801605816016058160160581600000000028a016058160a016058160160581605805816058160008201605816020160581601605816006058160020805816058080581605805816058160160181605800881616160585858205858581616160585858581606161600
private def word6_8 : Nat := 0x0
private def guide6_8 : Nat := 0x159658
private def word6_9 : Nat := 0x1f5d4385191a298160000001f5c2d29c29c8980e0000001f517629c29c8980e0000001f5b85a53853913034000000bea70b13a5391301c0000003eb70b6266264a60701000007d46b6285a64a80380000007d6e0e285a64a80380000007b8692aa5a64aa0380000007ba5c2348b32b440e0004000fadc1c30b4e950070000000f7641c34b2e454070000000bf642c30b36354070000000f76d0585166a6a82c0400001eec8386965c8a80e0000001f579070d2cb9150380800003dd8454d2cb51501c0000003ebb20e1a59722a0700020006f42b19a5999a80380000007d6e16328b313500e0200000bf5c846696656a01c0008001f5b3511945989a80d01080007d58d29a5a94a80580000007d58d0db1aa4a80980000007d7e119a5a95a80980000006bc78e945c6aac0580000007d70b1945d89a80580000007b8fc2334b52b501a0200000fab1a534b52950070000000fab634a696a52a00e0400001f51746746af2a00e0000001af6c79ad2d425401c0800003dc317528cb91501c0000003eb750e245c64a80701000000f4ba263a357150430800000fad63cd696a12a01c0400001f545b1e6b4b50950073200000defa2338b533500b0000000fa9f846696a56a00e0400001bdd476616a66a00e0000001ee370ecc2d4ad40580800002fd817628eb45501c0000003dc7a0e1c5d722a0701000007b8e16328bb13500e0200000de9f446716a66a01c0400001ee3468ce2d4ad40380800003ebd1f846696a56a00e6400001f5d4428d6a16a00e0000001f5d4328c69c8880e0000001f563436c6a92a00e0000001f5b8464c68d6a00e0000001bd14c6956666a00e00000003e6c694d2d4a540980800003eb858ca2cc4d401c0000003eb7511945989a80b00020007d70a9c31c29a20380000007d6ea13863853440e0004000bf05a5263ced50070000000fa9d44a516626a02c0400001eec0bb1471a2a80e0000001ee7906698eb9110380800003ea70b1945989a80701000007d5dd446516626a0380808000351ac6694a36a0260000001f512e6694a36b00e0000001f5e358cd2946d401c0000043ea3394d294ad401c0000003ebb0b6165272260390000000d46a5ca528da20980000005fb066c65296a20380000007d7616c70a4c950072000000f75c2169c70954070000000faea2169971150070000000faea2348c7094c0b0000000f77c2568c70954130000000fa9c2c49c74c4c070000000fadd442938e12981c0400001f5d446518e22980e0000001f5ba88ca31c4530380800003dc33b8a31c45501c0000003ebb0b5946388a60701000007d453334e388ac0380000007d66a2169c709580e0004000fab38195a71c4550700820003ddc6a5a71c25501c0000003eafe14b4e384aa0b01000007d5ea2169c709580e0200000f753858538ea8981c0400001eec5e06569c71154073200000fab18dcd38e22a81c0400001f553e14b4e384aa0e02020006f7511a46384a60980000007d70b5c47384a60980000007d70b5c47384a60380000007d7e16b88e7094c072000000
private def guide6_9 : Nat := 0x520580581600580581600580581600c805805816005805816016058016016058058160058058160160580660a3232001b602a8aa0aa2a801601600581601605806d8120580581600580581600c80000019e6180aa2a82a8aa00580580580160580581601605800006280aa0aa2a801601605805816005805816016058066000000000638000aa2a8000000000000000000648016058160160581600006d8000aa0aa2a8000000001b600581601605800019200002a80000e80000aa000000000000000064801605805816058000000619860000000002a80000000000000002e8000628016058058160160580660321a2aa8000000001b60001b60001880581601b6048a5480001b600c80581600681616160102000000580e058160160160580160580580581601980948006d80001a01a0680160580581600c840018a00000000618002800000000a00000d8000068016016058058160198108006d802002480001b600000805816000845858008
private def word6_10 : Nat := 0x37b8570d711c5301c00000037b85715711c5301c00000037ba8749711d1301c00000037ab0ae1ae238a603802000071a6ac10e22ca14380000007d5ea1c25c4744c0d0000100fad770709711b1307000104037b85715711c5301c0000003eb85b117116d101c0000003eba89497116d601c0000003dd84accad1c5502c00000006a358d58d18d104c00000006a358cd8d1ed404c0000003eb708c98d1ad401c0000003dda0ac98d1cd501c0000003dd6e11931a35a80700020007d7511a31a31a20380000007d7511a31a31a20380000007d6e11931a35a80380000006f7511931a39a80380000007badc2326346b50160004000f760ec26c47354070000000f71b8464c68d6a01c0400001f515b84d88f8b00e0000001f5225ac98d1ed60380800003dc55c2326346b501a0210000f7612b32b47154070000000f7612b32b47154070000000fae12b52b46b440700000001ac1a56a568d6882a0000201f5c216a568d6880e0000001f58342d4ad1ad10340000403dc33715d11e5501c0000003eaf095a95a38aa0b0100000616662aa2234a0c380000005f98d0b52b46d440e0200000f70d2b32b47b54070000000fa8f2b32b46b58070000000
private def guide6_10 : Nat := 0x98800aa0aa2a8000a60a629801a0680160580581600aa0002a82a80e80002a800000298a60000681a005816058058160580000aa000298298a60000680681a0058160160580000002a800000298a6000000068000002800006801605816016058160000001862a8000000000000000186298000006181a0058160160580581601981858580816161600208
private def word6_11 : Nat := 0x7bae11a6628caa0380000007d70a628ca2da80580000006bcea0c51945b500b0004000fafc2c51935b50070000000fa8bb451935b500b0000000fa9f858a326b6a0160400001f5d4189330b6a00e0000001f5d446598a32b00e0000001af7708cb31465501c0800003ddf098bb1165501c0000002fcf0a5284d71501c00000035fbe1197622caa0381000007b8635a564ccaa0580000007b8ee2b4a135c540e0200000f7642992931b540b0000000d7dd423252636b0160400001bd3f0b14a4e6d401c0800003ea45dda9498f280388000007d4ee2c5293db500b0200000deb47e162949cda80587000007b8635a564ccaa0380000005f8fc2b4a135c54070200000d7bdc465d88b2a80e0400001ee39fc232ec45954070e00000
private def guide6_11 : Nat := 0x1aaa0ae0ae0ae0058160160580160580581601605802b8ae0018e0ae2b8016058160160581600581605805816058058160580124805816016058480581601605805816012480580581612016016058058160124805816016058161201605805816058058160580282b800002b80000002b8ae0058160160580581600a000005182b8ae2b80160581601605816016058160049200000000000480581601605805816012480000000258000480580581601605804920320c800004825800032120160580581605805816058028161605858581616160585858078
private def word6_12 : Nat := 0x37ba875465465402c00000037ba88517146d101c0000003eb8585565465403400000037ba88517146d101c0000003eae8d54c5465401c00000035ef50ea8ca8ca80681000006f70b4a8c98da80580000006f7211966d8ca80580000007ba61593622daa0580000006f5bc2548db19500b0200000d793857252a36a8160400001bdc2c2ab2a36a00e0000001f5c2d88b88b6881a0000001bdf84a59aa32a00e0000001f598274d94b688160000001f5784a91b632a00e0000001f51732a5263ca0160000001af270ad4a546d402c0800003eb7085264c6d401c00000035e7510a4c98da80381000007d5e12946d8ca80380000007d5bc2528db1950070200000
private def guide6_12 : Nat := 0x41601605801601605801601605800581601605816005816016058160058160160581600058058160058058160160580160160580581601980006d80160160580160580581600018e0018e005816058058160580160581601605816000061861986005816016058058160058160160580581600001860058058160160580160160580581601980a006d8016058058160068006d8000006d80160580581601b600c8006d801601605801a00000619860006286198600581601605805816006868058581616160585858050908288a218605816005816058058160160581600581605805816016058160109081002e8ba0002e82e8ba005816058058160580288a202880000a20058160160581600684002e8618ba00002e8619862e8016058058160580581605804322a10581610581600681161616116161600
private def word6_13 : Nat := 0xfaea232e2459500b0000000fad063af251950070000000bf30664acb19540b0000000bf30664acb19540b0000000faea0c51945b50070000000
private def guide6_13 : Nat := 0x580581600580581600581601605800580580160160580160580581601c8826a6607087a9b600581600581601605808a1ea6d80160160580160580581601c86a6600c86e9b600c86e9b600581601605801a1a06868680585858161616058585800581601605816005816016058160058160160581600160160580160580581605801605805816058056168160160580581600581601605816005816016058160160581601581595840800fe00581605805816058016058160160581601595855800fe2a016058162a016058160160581601605816015958000fe000fe0003f8fe1fe3f8fe0058160580581605801a1a0a3f8fe0fe3f83f8fe005816058058160580581605805a1a1a01616160585858581616161600
private def word6_14 : Nat := 0x0
private def guide6_14 : Nat := 0x28d81605805805816005816016016058016058058058160068a0585858aa058581605858a05858581616058585816161601e78
private def word6_15 : Nat := 0x0
private def guide6_15 : Nat := 0xa0580581600581601605801a058585805858581616058585805858160585805858581616058585800205858085858161605858580080816020585858008
private def word6_16 : Nat := 0x0
private def guide6_16 : Nat := 0x208
private def word6_17 : Nat := 0x0
private def guide6_17 : Nat := 0x1619658
private def word6_18 : Nat := 0x0
private def guide6_18 : Nat := 0x59608
private def word6_19 : Nat := 0x0
private def guide6_19 : Nat := 0x1658208
private def word6_20 : Nat := 0x0
private def guide6_20 : Nat := 0x8208
private def word6_21 : Nat := 0x0
private def guide6_21 : Nat := 0x6480580581601201601605801a0861616160185858038
private def word6_22 : Nat := 0x0
private def guide6_22 : Nat := 0x108981e1e1e0421a1a068681a1a1a01616160585816161602a80e0e12016016058028038058160028a0583816160e0585858028
private def word6_23 : Nat := 0x0
private def guide6_23 : Nat := 0xe38

private theorem shape6 : profileOK (outerLines 6) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem frame6 : frameOK (outerLines 6) = true := by decide +kernel
set_option maxHeartbeats 100000000 in
private theorem symmetry6 : rules6.all (fun rs => rs.all (ruleOK (outerLines 6))) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem jobEq6 : walk rules6 6 (root (outerLines 6)) = jobs6 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_0 : verifyJob rules6 jobs6[0]! guide6_0 word6_0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_1 : verifyJob rules6 jobs6[1]! guide6_1 word6_1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_2 : verifyJob rules6 jobs6[2]! guide6_2 word6_2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_3 : verifyJob rules6 jobs6[3]! guide6_3 word6_3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_4 : verifyJob rules6 jobs6[4]! guide6_4 word6_4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_5 : verifyJob rules6 jobs6[5]! guide6_5 word6_5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_6 : verifyJob rules6 jobs6[6]! guide6_6 word6_6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_7 : verifyJob rules6 jobs6[7]! guide6_7 word6_7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_8 : verifyJob rules6 jobs6[8]! guide6_8 word6_8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_9 : verifyJob rules6 jobs6[9]! guide6_9 word6_9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_10 : verifyJob rules6 jobs6[10]! guide6_10 word6_10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_11 : verifyJob rules6 jobs6[11]! guide6_11 word6_11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_12 : verifyJob rules6 jobs6[12]! guide6_12 word6_12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_13 : verifyJob rules6 jobs6[13]! guide6_13 word6_13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_14 : verifyJob rules6 jobs6[14]! guide6_14 word6_14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_15 : verifyJob rules6 jobs6[15]! guide6_15 word6_15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_16 : verifyJob rules6 jobs6[16]! guide6_16 word6_16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_17 : verifyJob rules6 jobs6[17]! guide6_17 word6_17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_18 : verifyJob rules6 jobs6[18]! guide6_18 word6_18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_19 : verifyJob rules6 jobs6[19]! guide6_19 word6_19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_20 : verifyJob rules6 jobs6[20]! guide6_20 word6_20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_21 : verifyJob rules6 jobs6[21]! guide6_21 word6_21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_22 : verifyJob rules6 jobs6[22]! guide6_22 word6_22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem ok6_23 : verifyJob rules6 jobs6[23]! guide6_23 word6_23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
private theorem verified6 : ∀ s ∈ jobs6, ∃ g w, verifyJob rules6 s g w = true := by
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  change j < 24 at hj
  interval_cases j
  · exact ⟨guide6_0, word6_0, ok6_0⟩
  · exact ⟨guide6_1, word6_1, ok6_1⟩
  · exact ⟨guide6_2, word6_2, ok6_2⟩
  · exact ⟨guide6_3, word6_3, ok6_3⟩
  · exact ⟨guide6_4, word6_4, ok6_4⟩
  · exact ⟨guide6_5, word6_5, ok6_5⟩
  · exact ⟨guide6_6, word6_6, ok6_6⟩
  · exact ⟨guide6_7, word6_7, ok6_7⟩
  · exact ⟨guide6_8, word6_8, ok6_8⟩
  · exact ⟨guide6_9, word6_9, ok6_9⟩
  · exact ⟨guide6_10, word6_10, ok6_10⟩
  · exact ⟨guide6_11, word6_11, ok6_11⟩
  · exact ⟨guide6_12, word6_12, ok6_12⟩
  · exact ⟨guide6_13, word6_13, ok6_13⟩
  · exact ⟨guide6_14, word6_14, ok6_14⟩
  · exact ⟨guide6_15, word6_15, ok6_15⟩
  · exact ⟨guide6_16, word6_16, ok6_16⟩
  · exact ⟨guide6_17, word6_17, ok6_17⟩
  · exact ⟨guide6_18, word6_18, ok6_18⟩
  · exact ⟨guide6_19, word6_19, ok6_19⟩
  · exact ⟨guide6_20, word6_20, ok6_20⟩
  · exact ⟨guide6_21, word6_21, ok6_21⟩
  · exact ⟨guide6_22, word6_22, ok6_22⟩
  · exact ⟨guide6_23, word6_23, ok6_23⟩

private theorem prove6 (f : Nat → Fin 5) :
    Valid (blocks (outerLines 6) f) → ∃ colors, checkColors (blocks (outerLines 6) f) colors = true :=
  verified_profile shape6 frame6 symmetry6 jobEq6 verified6 f

private theorem solve :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  change ColorRange 1 6
  intro i hlo hhi f hv
  rw [← blocks_relabel i f] at hv ⊢
  interval_cases i
  · exact prove1 _ hv
  · exact prove2 _ hv
  · exact prove3 _ hv
  · exact prove4 _ hv
  · exact prove5 _ hv
  · exact prove6 _ hv

end E19FourOuter

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  E19FourOuter.solve
