import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Split the degree-five inside-star case by the five triples through its free point. -/

namespace E19InsideFiveHighBundle

open E19InsideShared


section
/- Give triples through the free point priority in the canonical inside-star order. -/

open Finset
open E19StarNormalize E19StarLayoutOrder E19StarWeightOrder
open E19InsideShared (encodeBlock)

namespace E19InsideFiveHighFirst

private def rotateRank (m : Nat) : Nat := if m < 4096 then m + 4096 else m - 4096

theorem rotate_bound {m : Nat} (hm : m < 8192) : rotateRank m < 8192 := by
  unfold rotateRank
  split <;> omega

theorem rotate_rotate {m : Nat} (hm : m < 8192) : rotateRank (rotateRank m) = m := by
  unfold rotateRank
  split <;> split <;> omega

private def encode (A : Block) : Nat := rotateRank (encodeBlock A)

private def decode (m : Nat) : Block := E19InsideShared.decode (rotateRank m)

theorem encode_bound (A : Block) : encode A < 8192 :=
  rotate_bound (E19InsideShared.mask_bound A)

theorem decode_encode (A : Block) : decode (encode A) = A := by
  unfold decode encode
  rw [rotate_rotate (E19InsideShared.mask_bound A), E19InsideShared.decode_encode]

private def ranked (D : Finset Block) : List Nat := (D.image encode).sort (· ≤ ·)

private def highKey (D : Finset Block) : Nat := weight (ranked D)

theorem equiv_minimal (D : Finset Block) :
    ∃ e : Fin 13 ≃ Fin 13, E19InsideShared.preserves e ∧
      ∀ q, E19InsideShared.preserves q →
        highKey (D.image (Finset.image e)) ≤
          highKey ((D.image (Finset.image e)).image (Finset.image q)) := by
  classical
  let Good (n : Nat) := ∃ r : Fin 13 ≃ Fin 13, E19InsideShared.preserves r ∧
    highKey (D.image (Finset.image r)) = n
  have h : ∃ n, Good n := ⟨_,Equiv.refl _,E19InsideShared.preserves_refl,rfl⟩
  obtain ⟨e,he,hkey⟩ := Nat.find_spec h
  refine ⟨e,he,fun q hq => ?_⟩
  rw [hkey]
  have heq : (D.image (Finset.image e)).image (Finset.image q) =
      D.image (Finset.image (e.trans q)) := by
    rw [image_image]
    congr 1
    funext A
    change (A.image e).image q = A.image (fun x => q (e x))
    rw [image_image]
    rfl
  rw [heq]
  exact Nat.find_min' h ⟨e.trans q,E19InsideShared.preserves_trans he hq,rfl⟩

private theorem encode_injective : Function.Injective encode :=
  fun A B h => (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))

theorem ranked_length (D : Finset Block) : (ranked D).length = D.card := by
  simp [ranked,card_image_of_injective _ encode_injective]

theorem ranked_bound (D : Finset Block) (x : Nat) (hx : x ∈ ranked D) : x < 8192 := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hx)
  exact encode_bound A

private theorem ranked_sublist {D E : Finset Block} (hDE : D ⊆ E) :
    (ranked D).Sublist (ranked E) := by
  apply List.sublist_of_subperm_of_sortedLE
  · apply List.subperm_of_subset (sort_nodup _ (· ≤ ·))
    intro x hx
    exact (mem_sort (· ≤ ·)).mpr
      (image_subset_image hDE ((mem_sort (· ≤ ·)).mp hx))
  · exact (pairwise_sort _ _).sortedLE
  · exact (pairwise_sort _ _).sortedLE

theorem prefix_le (D : Finset Block) (k : Nat) (e : Fin 13 ≃ Fin 13)
    (hk : k ≤ (ranked D).length)
    (hmin : highKey D ≤ highKey (D.image (Finset.image e))) :
    weight ((ranked D).take k) ≤
      highKey (((((ranked D).take k).map decode).toFinset).image (Finset.image e)) := by
  let xs := (ranked D).take k
  let P := (xs.map decode).toFinset
  have hPD : P ⊆ D := by
    intro A hA
    obtain ⟨m,hm,hAm⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
    rw [decode_encode] at hAm
    exact hAm ▸ hB
  have hPkey : P.image encode = xs.toFinset := by
    ext x
    constructor
    · rintro hx
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
      obtain ⟨B,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
      simpa only [decode_encode,List.mem_toFinset] using hm
    · intro hx
      have hm := List.mem_toFinset.mp hx
      obtain ⟨B,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
      exact mem_image.mpr ⟨B,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,decode_encode B⟩),rfl⟩
  have hcardP : P.card = k := by
    rw [← card_image_of_injective _ encode_injective,hPkey,List.toFinset_card_of_nodup]
    · simp [xs,Nat.min_eq_left hk]
    · exact (sort_nodup _ _).sublist (List.take_sublist k (ranked D))
  let E := D.image (Finset.image e)
  let PE := P.image (Finset.image e)
  have hmap : Function.Injective (Finset.image e : Block → Block) := image_injective e.injective
  have hlenE : (ranked D).length = (ranked E).length := by
    simp only [ranked_length,E,card_image_of_injective _ hmap]
  have hlenPE : (ranked PE).length = k := by
    rw [ranked_length,show PE.card = P.card from card_image_of_injective _ hmap,hcardP]
  have hsub : (ranked PE).Sublist (ranked E) := ranked_sublist (image_subset_image hPD)
  have hordered := take_of_sublist _ _ hsub (pairwise_sort _ _)
  rw [hlenPE] at hordered
  have hprefix : weight xs ≤ weight ((ranked E).take k) :=
    minimum_prefix (ranked D) (ranked E) k hlenE (ranked_bound E) hmin
  exact hprefix.trans (weight_mono hordered)

private def mapRank (code m : Nat) : Nat :=
  rotateRank (E19InsideShared.mapMask code (rotateRank m))

theorem mapRank_eq (code m : Nat) :
    mapRank code m = encode ((decode m).image (E19InsideShared.label code)) := by
  rw [mapRank,E19InsideShared.mapMask_eq]
  rfl

private def prefixOK (xs : List Nat) : Bool :=
  E19InsideShared.codes.all fun c =>
    Nat.ble (weight xs) (weight ((xs.map (mapRank c)).toFinset.sort (· ≤ ·)))

theorem prefixOK_of_minimal (D : Finset Block) (k : Nat) (hk : k ≤ (ranked D).length)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19InsideShared.preserves q →
      highKey D ≤ highKey (D.image (Finset.image q))) :
    prefixOK ((ranked D).take k) = true := by
  apply List.all_eq_true.mpr
  intro code hc
  obtain ⟨e,he,hp⟩ := E19InsideShared.equivalence code hc
  have himage (xs : List Nat) :
      ((((xs.map decode).toFinset).image (Finset.image e)).image encode) =
        (xs.map (mapRank code)).toFinset := by
    ext m
    simp only [mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,⟨_,⟨n,hn,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,hn,by rw [mapRank_eq,← he]⟩
    · rintro ⟨n,hn,rfl⟩
      rw [mapRank_eq,← he]
      exact ⟨_,⟨_,⟨n,hn,rfl⟩,rfl⟩,rfl⟩
  rw [Nat.ble_eq]
  change weight ((ranked D).take k) ≤ _
  have h := prefix_le D k e hk (hmin e hp)
  simpa only [highKey,ranked,himage] using h

end E19InsideFiveHighFirst
end



section
/- Relabel points and reorder large blocks in a pair-sum certificate. -/

open Finset E19StarPairAvailability E19StarPairAvailabilityCert
open E19InsideShared (encodeBlock)

namespace E19InsideFiveTransport

private def pack : List Nat → Nat
  | [] => 0
  | n :: ns => n + 16 * pack ns

theorem packed_digit (ds : List Nat) (hd : ∀ d ∈ ds, d < 16) (i : Nat) (hi : i < ds.length) :
    digit (pack ds) i = ds[i] := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    have h0 := hd d (by simp)
    have ht (x : Nat) (hx : x ∈ ds) : x < 16 := hd x (by simp [hx])
    cases i with
    | zero => simp only [pack,digit,Nat.mul_zero,Nat.shiftRight_zero,List.getElem_cons_zero]; omega
    | succ i =>
      have hi' : i < ds.length := by simp only [List.length_cons] at hi; omega
      simp only [pack,digit,List.getElem_cons_succ]
      rw [show 4 * (i+1) = 4 + 4*i by omega, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 4]
      have hdiv : (d + 16 * pack ds) / 2^4 = pack ds := by omega
      rw [hdiv]
      exact ih ht i hi'

private theorem encoded_digit (F : Fin 13 → Fin 13) (i : Fin 13) :
    digit (pack (List.ofFn fun j => (F j).val)) i.val = (F i).val := by
  have hi : i.val < (List.ofFn fun j => (F j).val).length := by simp
  rw [packed_digit _ _ _ hi,List.getElem_ofFn]
  intro d hd
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  exact (F j).isLt.trans (by decide)

private theorem mem_bit (A : Block) (i : Fin 13) :
    (encodeBlock A).testBit i.val = true ↔ i ∈ A := by
  have h : i ∈ E19InsideShared.decode (encodeBlock A) ↔ i ∈ A := by
    rw [E19InsideShared.decode_encode]
  simpa only [E19InsideShared.decode,mem_filter,mem_univ,true_and] using h

private theorem packed_perm (F : Fin 13 ≃ Fin 13) :
    permOK (pack (List.ofFn fun j => (F j).val))
      (pack (List.ofFn fun j => (F.symm j).val)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Nat.blt (digit _ j.val) 13 && Nat.blt (digit _ j.val) 13 &&
    (digit _ (digit _ j.val) == j.val) &&
    (digit _ (digit _ j.val) == j.val)) = true
  simp only [encoded_digit,F.symm_apply_apply,F.apply_symm_apply,Nat.blt_eq,
    beq_self_eq_true,Bool.and_true,Bool.and_eq_true]
  exact ⟨(F j).isLt,(F.symm j).isLt⟩

private theorem decode_perm (f g : Nat) (h : permOK f g = true) :
    ∃ F : Fin 13 ≃ Fin 13,
      (∀ i, (F i).val = digit f i.val) ∧ (∀ i, (F.symm i).val = digit g i.val) := by
  have bounds (i : Fin 13) :=
    List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have spec (i : Fin 13) :
      digit f i.val < 13 ∧ digit g i.val < 13 ∧
        digit g (digit f i.val) = i.val ∧ digit f (digit g i.val) = i.val := by
    simpa [Bool.and_eq_true,Nat.blt_eq,and_assoc] using bounds i
  refine ⟨⟨fun i => ⟨digit f i.val,(spec i).1⟩,
    fun i => ⟨digit g i.val,(spec i).2.1⟩,
    fun i => Fin.ext (spec i).2.2.1, fun i => Fin.ext (spec i).2.2.2⟩, ?_,?_⟩
  · intro i
    rfl
  · intro i
    rfl

private theorem row_mem (B : List Block) (c : Nat) (x : Nat × Nat) :
    x ∈ rows (B.map encodeBlock) c ↔ ∃ (i : Nat) (hi : i < B.length),
      (encodeBlock B[i],digit c i) = x := by
  constructor
  · intro hx
    obtain ⟨⟨b,i⟩,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi,he⟩ := List.mem_zipIdx' hm
    simp only [List.length_map] at hi
    refine ⟨i,hi,?_⟩
    simpa only [List.getElem_map] using congrArg (fun m => (m,digit c i)) he.symm
  · rintro ⟨i,hi,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(encodeBlock B[i],i),?_ ,rfl⟩
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [hi]

private theorem near_bit (i j : Nat) (L : List Nat) :
    (E19InsideShared.neighbors i L).testBit j = true ↔
      ∃ b ∈ L, b.testBit i = true ∧ b.testBit j = true := by
  induction L with
  | nil => simp [E19InsideShared.neighbors]
  | cons b L ih =>
    cases h : b.testBit i <;>
      simp [E19InsideShared.neighbors, h, Nat.testBit_or, ih, List.mem_cons,
        or_and_right, exists_or]

private theorem near_blocks (B : List Block) (i j : Fin 13) :
    (E19InsideShared.neighbors i.val (B.map encodeBlock)).testBit j.val = true ↔
      ∃ A ∈ B, i ∈ A ∧ j ∈ A := by
  rw [near_bit]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨A,hA,rfl⟩,hi,hj⟩
    exact ⟨A,hA,(mem_bit _ _).mp hi,(mem_bit _ _).mp hj⟩
  · rintro ⟨A,hA,hi,hj⟩
    exact ⟨encodeBlock A,⟨A,hA,rfl⟩,(mem_bit _ _).mpr hi,(mem_bit _ _).mpr hj⟩

private theorem mask_injective : Function.Injective encodeBlock :=
  fun A B h => (E19InsideShared.decode_encode A).symm.trans
    ((congrArg E19InsideShared.decode h).trans (E19InsideShared.decode_encode B))

private theorem land_zero (A B : Block) :
    encodeBlock A &&& encodeBlock B = 0 ↔ Disjoint A B := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hiA hiB
    have hx := congrArg (fun n : Nat => n.testBit i.val) h
    simp [(mem_bit _ _).mpr hiA,(mem_bit _ _).mpr hiB] at hx
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_land,Nat.zero_testBit]
    by_cases hn : n < 13
    · let i : Fin 13 := ⟨n,hn⟩
      change ((encodeBlock A).testBit i.val && (encodeBlock B).testBit i.val) = false
      cases hA : (encodeBlock A).testBit i.val
      · rfl
      · simpa [hA] using Bool.eq_false_iff.mpr (fun hB =>
          Finset.disjoint_left.mp h ((mem_bit _ _).mp hA) ((mem_bit _ _).mp hB))
    · have hl : encodeBlock A < 2^n :=
        (E19InsideShared.mask_bound A).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hl]

private theorem agree_iff (A B : Block) (a b : Nat) :
    agree (encodeBlock A,a) (encodeBlock B,b) ↔ A = B ∨ a ≠ b ∨ Disjoint A B := by
  simp only [agree,land_zero]
  exact or_congr ⟨fun h => mask_injective h,congrArg encodeBlock⟩ Iff.rfl

private def paired (F : Fin 13 ≃ Fin 13) (c : Nat) (i : Fin 13) : Fin 13 :=
  F.symm ⟨(c + 13 - (F i).val) % 13, Nat.mod_lt _ (by decide)⟩

private theorem partner_val {F : Fin 13 ≃ Fin 13} {f g : Nat}
    (hf : ∀ i, (F i).val = digit f i.val)
    (hg : ∀ i, (F.symm i).val = digit g i.val) (c : Nat) (i : Fin 13) :
    partner f g c i.val = (paired F c i).val := by
  simp only [partner,paired,hg,← hf]

private theorem available_iff (B : List Block) (A : Block) (c f g : Nat)
    (F : Fin 13 ≃ Fin 13) (hf : ∀ i, (F i).val = digit f i.val)
    (hg : ∀ i, (F.symm i).val = digit g i.val) :
    available (B.map encodeBlock) f g (encodeBlock A,c) = true ↔
      c < 13 ∧ ∀ i ∈ A, paired F c i = i ∨ ∃ C ∈ B, i ∈ C ∧ paired F c i ∈ C := by
  simp only [available,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h i hi
    have H := h i.val (List.mem_range.mpr i.isLt)
    rw [partner_val hf hg,(mem_bit _ _).mpr hi] at H
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,near_blocks] at H
    exact H.imp Fin.ext id
  · intro h v hv
    let i : Fin 13 := ⟨v,List.mem_range.mp hv⟩
    change (!(encodeBlock A).testBit i.val || (partner f g c i.val == i.val) ||
      (E19InsideShared.neighbors i.val (B.map encodeBlock)).testBit
        (partner f g c i.val)) = true
    by_cases hi : i ∈ A
    · rw [partner_val hf hg,(mem_bit _ _).mpr hi]
      simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,near_blocks]
      exact (h i hi).imp (congrArg Fin.val) id
    · have H : (encodeBlock A).testBit i.val = false :=
        Bool.eq_false_iff.mpr (fun hv => hi ((mem_bit _ _).mp hv))
      simp [H]

private theorem same_partner (e F : Fin 13 ≃ Fin 13) (c : Nat) (i : Fin 13) :
    e (paired (e.trans F) c i) = paired F c (e i) := by
  simp [paired]

theorem relabel (B C : List Block) (e : Fin 13 ≃ Fin 13)
    (hC : ∀ A : Block, A ∈ C ↔ ∃ D ∈ B, D.image e = A)
    (f g c : Nat) (h : check (C.map encodeBlock) f g c = true) :
    ∃ f' g' c', check (B.map encodeBlock) f' g' c' = true := by
  classical
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨hp,hagree⟩,hav⟩ := h
  obtain ⟨F,hf,hg⟩ := decode_perm f g hp
  have horig (u : Block) (hu : u ∈ B) :
      ∃ k : Nat, (encodeBlock (u.image e),k) ∈ rows (C.map encodeBlock) c := by
    have hm := (hC (u.image e)).mpr ⟨u,hu,rfl⟩
    obtain ⟨i,hi,his⟩ := List.mem_iff_getElem.mp hm
    exact ⟨digit c i,(row_mem C c _).mpr ⟨i,hi,by rw [his]⟩⟩
  let color (u : Block) : Nat :=
    if H : ∃ k : Nat, (encodeBlock (u.image e),k) ∈ rows (C.map encodeBlock) c
      then H.choose else 0
  have row_old (u : Block) (hu : u ∈ B) :
      (encodeBlock (u.image e),color u) ∈ rows (C.map encodeBlock) c := by
    simpa only [color,dif_pos (horig u hu)] using (horig u hu).choose_spec
  have av_old (u : Block) (hu : u ∈ B) :=
    (available_iff C (u.image e) (color u) f g F hf hg).mp
      (List.all_eq_true.mp hav _ (row_old u hu))
  let F' := e.trans F
  let f' := pack (List.ofFn fun j => (F' j).val)
  let g' := pack (List.ofFn fun j => (F'.symm j).val)
  let c' := pack (B.map color)
  have hf' : ∀ i, (F' i).val = digit f' i.val := fun i => (encoded_digit F' i).symm
  have hg' : ∀ i, (F'.symm i).val = digit g' i.val := fun i => (encoded_digit F'.symm i).symm
  have row_new (x : Nat × Nat) (hx : x ∈ rows (B.map encodeBlock) c') :
      ∃ u ∈ B, (encodeBlock u,color u) = x := by
    obtain ⟨i,hi,rfl⟩ := (row_mem B c' x).mp hx
    have hlen : i < (B.map color).length := by simpa using hi
    have hc' : digit c' i = color B[i] := by
      rw [show c' = pack (B.map color) by rfl,packed_digit _ _ _ hlen,List.getElem_map]
      intro k hk
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
      exact (av_old u hu).1.trans (by decide)
    exact ⟨B[i],List.getElem_mem hi,by rw [hc']⟩
  refine ⟨f',g',c',?_⟩
  simp only [check,Bool.and_eq_true]
  refine ⟨⟨packed_perm F',?_⟩,?_⟩
  · apply decide_eq_true
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    obtain ⟨u,hu,hea⟩ := row_new _ (List.getElem_mem hi)
    obtain ⟨v,hv,heb⟩ := row_new _ (List.getElem_mem hj)
    rw [← hea,← heb]
    have H := of_decide_eq_true hagree
    have hold : agree (encodeBlock (u.image e),color u) (encodeBlock (v.image e),color v) := by
      by_cases he : (encodeBlock (u.image e),color u) = (encodeBlock (v.image e),color v)
      · exact Or.inl (congrArg Prod.fst he)
      · exact H.forall (row_old u hu) (row_old v hv) he
    apply (agree_iff _ _ _ _).mpr
    rcases (agree_iff _ _ _ _).mp hold with he | hn | hd
    · exact Or.inl (Finset.image_injective e.injective he)
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr hd.of_image_finset)
  · apply List.all_eq_true.mpr
    intro row hr
    obtain ⟨u,hu,rfl⟩ := row_new row hr
    refine (available_iff _ _ _ _ _ F' hf' hg').mpr ⟨(av_old u hu).1,?_⟩
    intro i hi
    have H := (av_old u hu).2 (e i) (Finset.mem_image_of_mem e hi)
    rw [← same_partner e F] at H
    rcases H with he | ⟨A,hA,hiA,hjA⟩
    · exact Or.inl (e.injective he)
    · obtain ⟨D,hD,rfl⟩ := (hC A).mp hA
      have from_image (x : Fin 13) (hx : e x ∈ D.image e) : x ∈ D := by
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
        rwa [e.injective he] at hy
      exact Or.inr ⟨D,hD,from_image _ hiA,from_image _ hjA⟩

end E19InsideFiveTransport
end



section
/- Check two-triple extensions using one table of available colors per triple. -/

open E19StarPairAvailabilityCert
open E19InsideShared (Plan)
open E19InsideShared (extendTwo lastFits)

namespace E19InsideFivePalette

private abbrev Palette := Nat × List (Nat × Nat)

private def rowsFor (m colors : Nat) : List Nat :=
  ((List.range 13).filter colors.testBit).map (fun k => 16*m+k)

private def asPlan (p : Palette) : Plan :=
  (p.1,p.2.flatMap fun (m,colors) => rowsFor m colors)

private def colorSet (p : Palette) (m : Nat) : Nat :=
  ((p.2.lookup m).getD 0)

private theorem bits_of_lookup (p : Palette) (m k : Nat)
    (hk : k < 13) (h : (colorSet p m).testBit k = true) :
    16*m+k ∈ (asPlan p).2 := by
  unfold colorSet at h
  cases hl : p.2.lookup m with
  | none => simp [hl] at h
  | some colors =>
    obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp hl
    have hr : (m,colors) ∈ p.2 := by simp [he]
    simp only [hl,Option.getD_some] at h
    exact List.mem_flatMap.mpr ⟨(m,colors),hr,List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,h⟩,rfl⟩⟩

private def choices (a b : Nat) : List (Nat × Nat) :=
  let x := a.log2
  let y := b.log2
  [(x,y),((a ^^^ (1 <<< x)).log2,y),(x,(b ^^^ (1 <<< y)).log2)]

private def pairFits (a b aset bset : Nat) (xy : Nat × Nat) : Bool :=
  Nat.blt xy.1 13 && Nat.blt xy.2 13 &&
  aset.testBit xy.1 && bset.testBit xy.2 && decide (agree (a,xy.1) (b,xy.2))

private def covers (p : Palette) (a b : Nat) : Bool :=
  let aset := colorSet p a
  let bset := colorSet p b
  (choices aset bset).any (pairFits a b aset bset)

private def checked (L : List Nat) (palettes : List Palette) : Bool :=
  E19InsideShared.checkPlans L (palettes.map asPlan)

private def covered (palettes : List Palette) (a b : Nat) : Bool :=
  palettes.any fun p => covers p a b

private theorem pair_of_plan (L : List Nat) (p : Plan)
    (h : E19InsideShared.checkPlan L p = true)
    (a b x y : Nat) (hx : x < 13) (hy : y < 13)
    (ha : 16*a+x ∈ p.2) (hb : 16*b+y ∈ p.2) (hab : agree (a,x) (b,y)) :
    ∃ f g c, E19InsideShared.check (L ++ [a,b]) f g c = true := by
  unfold E19InsideShared.checkPlan at h
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  have hcheck := E19InsideShared.prefix_certificate L p.1 hp
  have part (m c : Nat) (hc : c < 13) (hw : 16*m+c ∈ p.2) :=
    List.all_eq_true.mp ht _ hw
  have hax := part a x hx ha
  have hby := part b y hy hb
  have eqDiv (m c : Nat) (hc : c < 13) : (16*m+c)/16 = m := by omega
  have eqMod (m c : Nat) (hc : c < 13) : (16*m+c)%16 = c := by omega
  rw [eqDiv a x hx,eqMod a x hx] at hax
  rw [eqDiv b y hy,eqMod b y hy] at hby
  obtain ⟨cc,hcc⟩ := extendTwo hcheck hax hby hab
  exact ⟨_,_,cc,hcc⟩

theorem sound (L : List Nat) (palettes : List Palette) (a b : Nat)
    (h : checked L palettes = true) (hab : covered palettes a b = true) :
    ∃ f g c, E19InsideShared.check (L ++ [a,b]) f g c = true := by
  obtain ⟨p,hp,hcover⟩ := List.any_eq_true.mp hab
  obtain ⟨⟨x,y⟩,_,hxy⟩ := List.any_eq_true.mp hcover
  simp only [pairFits,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at hxy
  obtain ⟨⟨⟨⟨hx,hy⟩,hxt⟩,hyt⟩,hag⟩ := hxy
  rw [checked,E19InsideShared.checkPlans_eq] at h
  have H := List.all_eq_true.mp h
    (asPlan p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact pair_of_plan L (asPlan p) H a b x y hx hy
    (bits_of_lookup p a x hx hxt) (bits_of_lookup p b y hy hyt) hag

end E19InsideFivePalette
end



section
/- Connect the old normalized layout to the high-mask-first certificate tree. -/

open Finset E19StarNormalize
open E19StarInsideEnumeration E19InsideFiveHighFirst
open E19InsideShared (compatible encodeBlock encodePoints blockPoints)

namespace E19InsideFiveGeometry

theorem encode_bit (A : Block) (i : Nat) :
    (encodeBlock A).testBit i = decide (∃ x ∈ A, (x : Fin 13).val = i) := by
  have H (l : List (Fin 13)) :
      (encodePoints l).testBit i = decide (∃ x ∈ l, x.val = i) := by
    induction l with
    | nil => simp [encodePoints]
    | cons x l ih =>
      simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,
        or_and_right,exists_or]
  simpa [encodeBlock,blockPoints] using H (blockPoints A)

theorem mem_decode (m : Nat) (x : Fin 13) :
    x ∈ E19InsideShared.decode m ↔ m.testBit x.val = true := by
  simp [E19InsideShared.decode]

theorem encode_decode {m : Nat} (hm : m < 8192) :
    encodeBlock (E19InsideShared.decode m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [encode_bit]
  by_cases hi : i < 13
  · let j : Fin 13 := ⟨i,hi⟩
    have E : (∃ x ∈ E19InsideShared.decode m, (x : Fin 13).val = i) ↔
        m.testBit i = true := by
      constructor
      · rintro ⟨x,hx,hxi⟩
        exact hxi ▸ (mem_decode m x).mp hx
      · intro h
        exact ⟨j,(mem_decode m j).mpr h,rfl⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using E
  · have H : m < 2^i := hm.trans_le (Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (show 13 ≤ i by omega))
    rw [Nat.testBit_lt_two_pow H]
    apply decide_eq_false
    rintro ⟨x,_,rfl⟩
    exact hi x.isLt

theorem decodeRank_encode (m : Nat) (hm : m < 8192) :
    encode (E19InsideFiveHighFirst.decode m) = m := by
  rw [encode,E19InsideFiveHighFirst.decode,encode_decode (rotate_bound hm),rotate_rotate hm]

private theorem encode_inter (A B : Block) :
    encodeBlock A &&& encodeBlock B = encodeBlock (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land,encode_bit,encode_bit,encode_bit,← Bool.decide_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨x,hx,hxi⟩,⟨y,hy,hyi⟩⟩
    have he : x = y := Fin.ext (hxi.trans hyi.symm)
    exact ⟨x,mem_inter.mpr ⟨hx,he.symm ▸ hy⟩,hxi⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,(mem_inter.mp hx).1,rfl⟩,⟨x,(mem_inter.mp hx).2,rfl⟩⟩

theorem compatible_card (A B : Block)
    (h : compatible (encodeBlock A) (encodeBlock B) = true) :
    (A ∩ B).card ≤ 1 := by
  have hc := beq_iff_eq.mp h
  change ((encodeBlock A &&& encodeBlock B) &&& (encodeBlock A &&& encodeBlock B)-1) = 0 at hc
  rw [encode_inter] at hc
  let S := A ∩ B
  change (encodeBlock S &&& (encodeBlock S - 1)) = 0 at hc
  by_cases hz : encodeBlock S = 0
  · have e : S = ∅ := by
      rw [← E19InsideShared.decode_encode S,hz]
      ext x
      simp [E19InsideShared.decode]
    simp [S,e]
  · obtain ⟨k,hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp hc
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' : (encodeBlock S).testBit x.val = true := by rw [encode_bit]; exact decide_eq_true ⟨x,hx,rfl⟩
    have hy' : (encodeBlock S).testBit y.val = true := by rw [encode_bit]; exact decide_eq_true ⟨y,hy,rfl⟩
    rw [hk,Nat.testBit_two_pow,decide_eq_true_eq] at hx' hy'
    exact Fin.ext (hx'.symm.trans hy')

theorem start_semantics :
    (start.map E19InsideShared.decode).toFinset =
      insert E19InsideShared.base E19InsideShared.petals := by
  decide +kernel

theorem pool_info (m : Nat) (hm : m ∈ pool) :
    m < 8192 ∧ (E19InsideShared.decode m).card = 3 ∧
    (0 : Fin 13) ∉ E19InsideShared.decode m ∧
    ∀ B ∈ insert E19InsideShared.base E19InsideShared.petals,
      (E19InsideShared.decode m ∩ B).card ≤ 1 := by
  rw [E19InsideShared.pool_eq] at hm
  obtain ⟨hr,he⟩ := List.mem_filter.mp hm
  have hb : m < 8192 := List.mem_range.mp hr
  simp only [eligible,Bool.and_eq_true] at he
  obtain ⟨⟨hc,hz⟩,hs⟩ := he
  refine ⟨hb,by simpa only [Nat.beq_eq] using hc,?_,?_⟩
  · intro hn
    have hbit : m.testBit 0 = true := (mem_decode m 0).mp hn
    rw [hbit] at hz
    exact (by decide : (!(true : Bool)) ≠ true) hz
  · intro B hB
    rw [← start_semantics,List.mem_toFinset] at hB
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hB
    have hn' : n < 8192 := by
      simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
    apply compatible_card
    rw [encode_decode hb,encode_decode hn']
    exact List.all_eq_true.mp hs n hn

end E19InsideFiveGeometry
end



section
/- Split the high-mask-first enumeration with checked rejection certificates. -/

open E19InsideFiveHighFirst E19StarInsideEnumeration
open E19InsideShared (compatible)
open E19InsideShared (zipAll)
open E19InsideShared (zipAll_exists)

namespace E19InsideFivePrefix

private def poolRank : List Nat := [10, 12, 18, 20, 34, 36, 40, 48, 66, 68, 72, 80, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 514, 516, 520, 528, 544, 576, 640, 768, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4138, 4140, 4146, 4148, 4170, 4172, 4178, 4180, 4234, 4236, 4242, 4244, 4258, 4260, 4264, 4272, 4290, 4292, 4296, 4304, 4362, 4364, 4370, 4372, 4386, 4388, 4392, 4400, 4418, 4420, 4424, 4432, 4618, 4620, 4626, 4628, 4642, 4644, 4648, 4656, 4674, 4676, 4680, 4688, 4738, 4740, 4744, 4752, 4768, 4800, 4866, 4868, 4872, 4880, 4896, 4928, 5130, 5132, 5138, 5140, 5154, 5156, 5160, 5168, 5186, 5188, 5192, 5200, 5250, 5252, 5256, 5264, 5280, 5312, 5378, 5380, 5384, 5392, 5408, 5440, 6184, 6192, 6216, 6224, 6280, 6288, 6304, 6336, 6408, 6416, 6432, 6464, 6664, 6672, 6688, 6720, 6784, 6912, 7176, 7184, 7200, 7232, 7296, 7424]

set_option maxRecDepth 10000 in
theorem poolRank_mem (m : Nat) :
    m ∈ poolRank ↔ m ∈ E19InsideShared.pool.map rotateRank := by
  have forward : (poolRank.all (fun n => (E19InsideShared.pool.map rotateRank).contains n)) = true := by
    decide +kernel
  have reverse : ((E19InsideShared.pool.map rotateRank).all (fun n => poolRank.contains n)) = true := by
    decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward m h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp reverse m h)⟩

private def sortRanks (xs : List Nat) : List Nat :=
  xs.dedup.insertionSort (· ≤ ·)

private theorem sortRanks_eq (xs : List Nat) :
    sortRanks xs = xs.toFinset.sort (· ≤ ·) := by
  have hp : (sortRanks xs).Perm xs.dedup := List.perm_insertionSort _ _
  have hnd : (sortRanks xs).Nodup := hp.nodup_iff.mpr (List.nodup_dedup _)
  have hs : (sortRanks xs).SortedLT :=
    (List.pairwise_insertionSort _ _).sortedLE.sortedLT_of_nodup hnd
  exact hs.eq_of_mem_iff (Finset.sortedLT_sort _) (fun m => by
    rw [hp.mem_iff,List.mem_dedup,Finset.mem_sort,List.mem_toFinset])

private def OrderedCompatible (a b : Nat) : Prop :=
  a < b ∧ compatible (rotateRank a) (rotateRank b) = true

private def available (xs : List Nat) (high : Bool) : List Nat :=
  poolRank.filter fun m => (Nat.blt m 4096 == high) &&
    xs.all fun a => Nat.blt a m && compatible (rotateRank a) (rotateRank m)

private def spans (xs : List Nat) : Prop := ∀ k ≤ xs.length, E19InsideFiveHighFirst.prefixOK (xs.take k) = true

private def layout (xs : List Nat) : List Nat := start ++ xs.map rotateRank

private def Good (xs : List Nat) : Prop :=
  ∃ f g c, E19InsideShared.check (layout xs) f g c = true

private def Need (nh nl : Nat) (xs : List Nat) : Prop :=
  ∀ (hs ls : List Nat), hs.length = nh → ls.length = nl →
    (∀ m ∈ hs, m ∈ poolRank ∧ m < 4096) →
    (∀ m ∈ ls, m ∈ poolRank ∧ 4096 ≤ m) →
    (xs ++ hs ++ ls).Pairwise OrderedCompatible →
    spans (xs ++ hs ++ ls) →
    admissible (layout (xs ++ hs ++ ls)) = true →
    Good (xs ++ hs ++ ls)

private theorem available_of (xs : List Nat) (m : Nat) (high : Bool)
    (hm : m ∈ poolRank) (hb : Nat.blt m 4096 = high)
    (h : ∀ a ∈ xs, OrderedCompatible a m) : m ∈ available xs high := by
  apply List.mem_filter.mpr
  refine ⟨hm, Bool.and_eq_true_iff.mpr ⟨by simp [hb],List.all_eq_true.mpr ?_⟩⟩
  intro a ha
  obtain ⟨hlt,hcomp⟩ := h a ha
  simp [Nat.blt_eq.mpr hlt,hcomp]

private theorem span_append (xs ys : List Nat) (h : spans (xs ++ ys)) :
    E19InsideFiveHighFirst.prefixOK xs = true := by
  simpa only [List.take_left] using h xs.length (by simp)

private def reject (xs : List Nat) (i : Nat) : Bool :=
  match E19InsideShared.codes[i]? with
  | none => false
  | some c => Nat.blt
      (E19InsideShared.weight (sortRanks (xs.map (mapRank c))))
      (E19InsideShared.weight xs)

theorem rejected (xs : List Nat) (i : Nat) (h : reject xs i = true)
    (hmin : E19InsideFiveHighFirst.prefixOK xs = true) : False := by
  unfold reject at h
  split at h
  next => contradiction
  next c hc =>
    have hm : c ∈ E19InsideShared.codes := List.mem_iff_getElem?.mpr ⟨i,hc⟩
    have hgood := List.all_eq_true.mp hmin c hm
    rw [sortRanks_eq] at h
    exact (Nat.not_lt_of_ge (Nat.ble_eq.mp hgood)) (Nat.blt_eq.mp h)

private def filterSplit (xs : List Nat) (high : Bool) (allowed codes : List Nat) : Bool :=
  zipAll (fun m r => allowed.contains m || reject (xs ++ [m]) r)
    (available xs high) codes

private theorem child_allowed (xs ys : List Nat) (m : Nat) (high : Bool) (allowed codes : List Nat)
    (h : filterSplit xs high allowed codes = true) (hm : m ∈ available xs high)
    (hmin : spans ((xs ++ [m]) ++ ys)) : m ∈ allowed := by
  obtain ⟨r,hr⟩ := zipAll_exists _ _ _ h hm
  rcases Bool.or_eq_true_iff.mp hr with hak | hbad
  · exact List.contains_iff_mem.mp hak
  · exact (rejected _ _ hbad (span_append _ _ hmin)).elim

theorem split_high (nh nl : Nat) (xs allowed codes : List Nat)
    (h : filterSplit xs true allowed codes = true)
    (children : ∀ m ∈ allowed, Need nh nl (xs ++ [m])) :
    Need (nh+1) nl xs := by
  intro hs ls hlen hll hhs hls hord hmin ha
  cases hs with
  | nil => simp at hlen
  | cons m hs =>
    have heq : xs ++ (m :: hs) ++ ls = (xs ++ [m]) ++ hs ++ ls := by
      simp [List.append_assoc]
    rw [heq] at hord hmin ha ⊢
    have hp : (xs ++ [m]).Pairwise OrderedCompatible :=
      ((List.pairwise_append (l₁ := xs ++ [m]) (l₂ := hs ++ ls)).mp
        (by simpa only [List.append_assoc] using hord)).1
    have htail := ((List.pairwise_append (l₁ := xs) (l₂ := [m])).mp hp).2.2
    have hm0 := hhs m (by simp)
    have hm := available_of xs m true hm0.1 (Nat.blt_eq.mpr hm0.2)
      (fun a ha => htail a ha m (by simp))
    have hnext := child_allowed xs (hs ++ ls) m true allowed codes h hm
      (by simpa only [List.append_assoc] using hmin)
    apply children m hnext hs ls _ hll
      (fun k hk => hhs k (List.mem_cons_of_mem _ hk)) hls hord hmin ha
    simp_all

theorem split_low (nl : Nat) (xs allowed codes : List Nat)
    (h : filterSplit xs false allowed codes = true)
    (children : ∀ m ∈ allowed, Need 0 nl (xs ++ [m])) :
    Need 0 (nl+1) xs := by
  intro hs ls hlen hll hhs hls hord hmin ha
  have hs0 := List.length_eq_zero_iff.mp hlen
  subst hs
  cases ls with
  | nil => simp at hll
  | cons m ls =>
    have heq : xs ++ [] ++ (m :: ls) = (xs ++ [m]) ++ [] ++ ls := by
      simp [List.append_assoc]
    rw [heq] at hord hmin ha ⊢
    have hp : (xs ++ [m]).Pairwise OrderedCompatible :=
      ((List.pairwise_append (l₁ := xs ++ [m]) (l₂ := ls)).mp (by simpa using hord)).1
    have htail := ((List.pairwise_append (l₁ := xs) (l₂ := [m])).mp hp).2.2
    have hm0 := hls m (by simp)
    have hfalse : Nat.blt m 4096 = false := Bool.eq_false_iff.mpr
      (fun h => (Nat.not_lt.mpr hm0.2) (Nat.blt_eq.mp h))
    have hm := available_of xs m false hm0.1 hfalse
      (fun a ha => htail a ha m (by simp))
    have hnext := child_allowed xs ls m false allowed codes h hm (by simpa using hmin)
    apply children m hnext [] ls rfl _ (by simp)
      (fun k hk => hls k (List.mem_cons_of_mem _ hk)) hord hmin ha
    simp_all

end E19InsideFivePrefix
end



section
/- Check a palette and the two remaining low masks. -/

open E19InsideFiveHighFirst E19InsideFivePrefix E19InsideFivePalette
open E19InsideShared (admissible)
open E19InsideShared (zipAll)
open E19InsideShared (zipAll_exists)

namespace E19InsideFiveTerminal

private def invalid (xs : List Nat) (i : Nat) : Bool :=
  Nat.blt i 13 && Nat.blt 5 ((layout xs).countP fun m => m.testBit i)

private theorem not_invalid (xs : List Nat) (i : Nat) (h : invalid xs i = true)
    (hvalid : admissible (layout xs) = true) : False := by
  have ht := Bool.and_eq_true_iff.mp h
  let j : Fin 13 := ⟨i,Nat.blt_eq.mp ht.1⟩
  have hj := List.all_eq_true.mp hvalid j (List.mem_finRange j)
  exact (Nat.not_lt_of_ge (Nat.ble_eq.mp hj)) (Nat.blt_eq.mp ht.2)

private def skipLayout (xs : List Nat) (r : Nat) : Bool :=
  if r < 13 then invalid xs r else reject xs (r-13)

private theorem not_omit (xs : List Nat) (r : Nat) (h : skipLayout xs r = true)
    (hmin : E19InsideFiveHighFirst.prefixOK xs = true) (hvalid : admissible (layout xs) = true) : False := by
  unfold skipLayout at h
  split at h
  · exact not_invalid xs r h hvalid
  · exact E19InsideFivePrefix.rejected xs (r-13) h hmin

private def words (size : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, n => n % (2^size) :: words size m (n >>> size)

private def unpack (size : Nat) (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,packed) => words size n packed

private def checkTail (xs : List Nat) (palettes : List Palette)
    (commands : List (Sum Nat (List (Nat × Nat)))) : Bool :=
  checked (layout xs) palettes &&
    zipAll (fun a action =>
      match action with
      | .inl r => reject (xs ++ [a]) r
      | .inr packed =>
        zipAll (fun b r => covered palettes (rotateRank a) (rotateRank b) ||
          skipLayout (xs ++ [a,b]) r)
          (available (xs ++ [a]) false) (unpack 12 packed))
      (available xs false) commands

private theorem low_available (xs : List Nat) (m : Nat) (hm : m ∈ poolRank ∧ 4096 ≤ m)
    (h : (xs ++ [m]).Pairwise OrderedCompatible) : m ∈ available xs false := by
  apply List.mem_filter.mpr
  refine ⟨hm.1,Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩⟩
  · have h' : Nat.blt m 4096 = false := Bool.eq_false_iff.mpr
      (fun h => (Nat.not_lt.mpr hm.2) (Nat.blt_eq.mp h))
    simp [h']
  · intro a ha
    obtain ⟨hl,hc⟩ := (List.pairwise_append.mp h).2.2 a ha m (by simp)
    simp [Nat.blt_eq.mpr hl,hc]

theorem verified (xs : List Nat) (palettes : List Palette)
    (commands : List (Sum Nat (List (Nat × Nat))))
    (checkedTail : checkTail xs palettes commands = true) :
    Need 0 2 xs := by
  intro hs ls hhs hls hhp hlp hp hmin hadm
  have hh := List.length_eq_zero_iff.mp hhs
  subst hs
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hls
  simp only [List.append_nil] at hp hmin hadm ⊢
  have hsplit :
      (xs ++ [a] ++ [b]).Pairwise OrderedCompatible := by
    simpa only [List.append_assoc,List.singleton_append] using hp
  have havA := low_available xs a (hlp a (by simp))
    ((List.pairwise_append.mp hsplit).1)
  have havB := low_available (xs ++ [a]) b (hlp b (by simp)) hsplit
  unfold checkTail at checkedTail
  obtain ⟨hpalette,hcommands⟩ := Bool.and_eq_true_iff.mp checkedTail
  obtain ⟨action,hact⟩ := zipAll_exists _ _ _ hcommands havA
  have hminA : E19InsideFiveHighFirst.prefixOK (xs ++ [a]) = true := by
    have keep := hmin (xs ++ [a]).length (by simp)
    have e : (xs ++ [a,b]) = (xs ++ [a]) ++ [b] := by simp [List.append_assoc]
    rw [e,List.take_left] at keep
    exact keep
  have hminB : E19InsideFiveHighFirst.prefixOK (xs ++ [a,b]) = true := by
    have keep := hmin (xs ++ [a,b]).length (by rfl)
    rw [List.take_length] at keep
    exact keep
  cases action with
  | inl r => exact (E19InsideFivePrefix.rejected _ _ hact hminA).elim
  | inr packed =>
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ hact havB
    rcases Bool.or_eq_true_iff.mp hr with hcover | hbad
    · simpa only [E19InsideFivePrefix.Good,layout,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using
        E19InsideFivePalette.sound (layout xs) palettes (rotateRank a) (rotateRank b) hpalette hcover
    · exact (not_omit _ _ hbad hminB hadm).elim

end E19InsideFiveTerminal
end



section
/- Transfer a degree-five layout to and from its high-mask-first representative. -/

open Finset E19StarNormalize E19StarInsideEnumeration
open E19InsideShared (pruned)
open E19InsideFiveHighFirst E19InsideFiveGeometry
open E19InsideFivePrefix (Need OrderedCompatible poolRank spans)
open E19InsideShared (encodeBlock compatible compatible_of_linear)

namespace E19InsideFiveLayout

private abbrev decodeBlock := E19InsideShared.decode

private def fixed : List Block := start.map decodeBlock

private theorem fixed_set :
    fixed.toFinset = insert E19InsideShared.base E19InsideShared.petals :=
  start_semantics

private theorem fixed_union : fixed.toFinset.biUnion id = univ.erase (12 : Fin 13) := by
  decide +kernel

private theorem fixed_center (A : Block) (ha : A ∈ fixed) : (0 : Fin 13) ∈ A := by
  have h : fixed.all (fun A => decide ((0 : Fin 13) ∈ A)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h A ha)

private theorem fixed_nd : fixed.Nodup := by decide +kernel

private theorem fixed_enc : fixed.map encodeBlock = start := by decide +kernel

private theorem toFinset_image (L : List Block) (e : Fin 13 ≃ Fin 13) :
    (L.map (Finset.image e)).toFinset = L.toFinset.image (Finset.image e) := by
  ext A
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]

private theorem fixed_image (e : Fin 13 ≃ Fin 13)
    (he : E19InsideShared.preserves e) :
    fixed.toFinset.image (Finset.image e) = fixed.toFinset := by
  rw [fixed_set,Finset.image_insert,he.2.1,he.2.2]

private theorem fixed_perm (e : Fin 13 ≃ Fin 13)
    (he : E19InsideShared.preserves e) :
    (fixed.map (Finset.image e)).Perm fixed := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact fixed_nd.map (Finset.image_injective e.injective)
  · exact fixed_nd
  · rw [toFinset_image,fixed_image e he]

private theorem preserves_free (e : Fin 13 ≃ Fin 13)
    (he : E19InsideShared.preserves e) : e 12 = 12 := by
  have hf := fixed_image e he
  have hu : (fixed.toFinset.biUnion id).image e = fixed.toFinset.biUnion id := by
    calc
      _ = (fixed.toFinset.image (Finset.image e)).biUnion id := ?_
      _ = _ := congrArg (fun X : Finset Block => X.biUnion id) hf
    ext x
    simp only [Finset.mem_image,Finset.mem_biUnion,id_eq]
    constructor
    · rintro ⟨y,⟨A,ha,hy⟩,rfl⟩
      exact ⟨A.image e,⟨A,ha,rfl⟩,mem_image_of_mem e hy⟩
    · rintro ⟨_,⟨A,ha,rfl⟩,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ⟨y,⟨A,ha,hy⟩,rfl⟩
  rw [fixed_union] at hu
  by_contra hn
  have hmem : e 12 ∈ (univ.erase (12 : Fin 13)).image e := by
    rw [hu]
    exact mem_erase.mpr ⟨hn,mem_univ _⟩
  obtain ⟨x,hx,heq⟩ := mem_image.mp hmem
  exact (mem_erase.mp hx).1 (e.injective heq)

private theorem image_contains (e : Fin 13 ≃ Fin 13) (A : Block) (x : Fin 13) :
    e x ∈ A.image e ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,hyx⟩ := mem_image.mp h
    rwa [e.injective hyx] at hy
  · exact mem_image_of_mem e

private def ranksToBlocks (D : Finset Block) : List Block :=
  (ranked D).map E19InsideFiveHighFirst.decode

theorem rank_mem (D : Finset Block) (m : Nat) :
    m ∈ ranked D ↔ ∃ A ∈ D, encode A = m := by
  simp only [ranked,mem_sort,mem_image]

private theorem rank_block_mem (D : Finset Block) (A : Block) :
    A ∈ ranksToBlocks D ↔ A ∈ D := by
  simp only [ranksToBlocks,List.mem_map]
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨B,hB,rfl⟩ := (rank_mem D m).mp hm
    simpa [E19InsideFiveHighFirst.decode_encode] using hB
  · intro hA
    exact ⟨encode A,(rank_mem D _).mpr ⟨A,hA,rfl⟩,decode_encode A⟩

private theorem rank_blocks_nd (D : Finset Block) : (ranksToBlocks D).Nodup := by
  apply List.Nodup.map_on _ (sort_nodup _ _)
  intro m hm n hn he
  have h := congrArg encode he
  simpa only [decodeRank_encode _ (ranked_bound _ _ hm),
    decodeRank_encode _ (ranked_bound _ _ hn)] using h

private theorem rank_blocks_enc (D : Finset Block) :
    (ranksToBlocks D).map encodeBlock = (ranked D).map rotateRank := by
  simp only [ranksToBlocks,List.map_map]
  apply List.map_congr_left
  intro m hm
  exact encode_decode (rotate_bound (ranked_bound _ _ hm))

private theorem count_at (B : List Block) (i : Fin 13) :
    ((B.map encodeBlock).countP fun m => m.testBit i.val) =
      B.countP (fun A => decide (i ∈ A)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro A hA
  simp only [Function.comp_apply,encode_bit,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,he⟩
    exact (Fin.ext he : j = i) ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

private theorem count_admissible (B : List Block) :
    admissible (B.map encodeBlock) = true ↔
    ∀ i : Fin 13, B.countP (fun A => decide (i ∈ A)) ≤ 5 := by
  unfold admissible
  simp only [List.all_eq_true,List.mem_finRange,Nat.ble_eq,count_at,true_implies]

private theorem ranked_compat (D : Finset Block)
    (hs : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (ranked D).Pairwise OrderedCompatible := by
  apply (Finset.sortedLT_sort (D.image encode)).pairwise.imp_of_mem
  intro m n hm hn hlt
  obtain ⟨A,hA,rfl⟩ := (rank_mem D m).mp hm
  obtain ⟨B,hB,rfl⟩ := (rank_mem D n).mp hn
  refine ⟨hlt,?_⟩
  unfold encode
  rw [rotate_rotate (E19InsideShared.mask_bound A),
    rotate_rotate (E19InsideShared.mask_bound B)]
  exact compatible_of_linear A B (hs _ hA _ hB (fun he => (ne_of_lt hlt) (congrArg encode he)))

private theorem ranked_pool (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hs : ∀ A ∈ D, ∀ B ∈ insert E19InsideShared.base E19InsideShared.petals,
      (A ∩ B).card ≤ 1)
    (hl : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ m ∈ ranked D, m ∈ poolRank := by
  have hpool := (E19InsideShared.mask_geometry D hD hs hl).1
  intro m hm
  obtain ⟨A,hA,rfl⟩ := (rank_mem D m).mp hm
  have ha := hpool (encodeBlock A) ((Finset.mem_sort _).mpr (mem_image_of_mem _ hA))
  rw [E19InsideFivePrefix.poolRank_mem]
  exact List.mem_map.mpr ⟨encodeBlock A,ha,rfl⟩

private theorem ranked_split (xs : List Nat) (hs : xs.Pairwise (· < ·)) :
    ∃ hi lo, xs = hi ++ lo ∧ (∀ m ∈ hi, m < 4096) ∧ (∀ m ∈ lo, 4096 ≤ m) ∧
      hi.length = xs.countP (fun m => Nat.blt m 4096) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hs
    by_cases H : a < 4096
    · obtain ⟨hi,lo,he,hh,hl,hlen⟩ := ih hs
      refine ⟨a::hi,lo,by simpa only [List.cons_append] using congrArg (List.cons a) he,?_,hl,?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact H
        · exact hh m hm
      · simp [Nat.blt_eq.mpr H,hlen]
    · have hn : ∀ m ∈ a::xs, 4096 ≤ m := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact (Nat.not_lt.mp H).trans (ha m hm).le
      have hno : ∀ x ∈ a::xs, Nat.blt x 4096 = false :=
        fun x hx => Bool.eq_false_iff.mpr (fun ht => (Nat.not_lt.mpr (hn x hx)) (Nat.blt_eq.mp ht))
      exact ⟨[],a::xs,rfl,by simp,hn,((List.countP_eq_zero).mpr (fun m hm => by simp [hno m hm])).symm⟩

private theorem rank_high (n : Nat) (hn : n < 8192) :
    Nat.blt n 4096 = (rotateRank n).testBit 12 := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.blt_eq,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  unfold rotateRank
  split <;> omega

private theorem covered_ranked (done : Need 5 3 [])
    (D : Finset Block) (hcard : D.card = 8)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hs : ∀ A ∈ D, ∀ B ∈ insert E19InsideShared.base E19InsideShared.petals,
      (A ∩ B).card ≤ 1)
    (hl : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : (ranksToBlocks D).countP (fun A => decide ((12 : Fin 13) ∈ A)) = 5)
    (hvalid : admissible (E19InsideFivePrefix.layout (ranked D)) = true)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19InsideShared.preserves q →
      highKey D ≤ highKey (D.image (Finset.image q))) :
    E19InsideFivePrefix.Good (ranked D) := by
  have hp := ranked_compat D hl
  have hsort : (ranked D).Pairwise (· < ·) := hp.imp And.left
  obtain ⟨hi,lo,he,hh,hlo,hnh⟩ := ranked_split (ranked D) hsort
  rw [← count_at,rank_blocks_enc,List.countP_map] at hdeg
  have H : (ranked D).countP (fun n => Nat.blt n 4096) =
      (ranked D).countP (fun n => (rotateRank n).testBit 12) :=
    List.countP_congr (fun n hn => by rw [rank_high n (ranked_bound _ _ hn)])
  have hn : hi.length = 5 := hnh.trans (H.trans hdeg)
  have hnl : lo.length = 3 := by
    have hh := congrArg List.length he
    rw [ranked_length,hcard,List.length_append,hn] at hh
    omega
  have hspan : spans (ranked D) := fun k hk => prefixOK_of_minimal _ _ hk hmin
  have him := ranked_pool D hD hs hl
  rw [he] at hspan hp hvalid ⊢
  exact done hi lo hn hnl
    (fun x hx => ⟨him x (he.symm ▸ List.mem_append_left _ hx),hh x hx⟩)
    (fun x hx => ⟨him x (he.symm ▸ List.mem_append_right _ hx),hlo x hx⟩)
    (by simpa using hp) (by simpa using hspan) (by simpa using hvalid)

private theorem preserve_inter (A B : Block) (e : Fin 13 ≃ Fin 13) :
    (A.image e ∩ B.image e).card = (A ∩ B).card := by
  rw [← Finset.image_inter A B e.injective,Finset.card_image_of_injective _ e.injective]

theorem close (done : Need 5 3 []) (G : List Nat)
    (hG : G ∈ pruned 8) (hvalid : admissible G = true)
    (hdegree : G.countP (fun m => m.testBit 12) = 5) :
    ∃ f g c, E19InsideShared.check G f g c = true := by
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hG
  obtain ⟨ys,hy,hlen,hpool,hs,hcomp,_⟩ := E19InsideShared.selections hxs
  simp only [List.nil_append] at hy
  subst ys
  let off : List Block := xs.map decodeBlock
  let D := off.toFinset
  have hbound (m : Nat) (hm : m ∈ xs) := (pool_info m (hpool m hm)).1
  have hoff_nd : off.Nodup := by
    apply List.Nodup.map_on _ hs.sortedLT.nodup
    intro m hm n hn he
    have H := congrArg encodeBlock he
    simpa only [encode_decode (hbound m hm),encode_decode (hbound n hn)] using H
  have hcardD : D.card = 8 := by
    rw [List.toFinset_card_of_nodup hoff_nd]
    simpa [off] using hlen
  have hD (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    exact ⟨(pool_info m (hpool m hm)).2.1,(pool_info m (hpool m hm)).2.2.1⟩
  have hside (A : Block) (ha : A ∈ D) (B : Block)
      (hb : B ∈ insert E19InsideShared.base E19InsideShared.petals) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact (pool_info m (hpool m hm)).2.2.2 _ hb
  let R (a b : Nat) := (decodeBlock a ∩ decodeBlock b).card ≤ 1
  let : Std.Symm R := ⟨fun a b h => by simpa only [R,inter_comm] using h⟩
  have hrel : xs.Pairwise R := by
    apply hcomp.imp_of_mem
    intro a b ha hb h
    apply compatible_card
    rw [encode_decode (hbound a ha),encode_decode (hbound b hb)]
    exact h
  have hlin (A : Block) (ha : A ∈ D) (B : Block) (hb : B ∈ D) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨b,hbm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact hrel.forall ham hbm (fun he => hne (congrArg decodeBlock he))
  obtain ⟨e,he,hmin⟩ := equiv_minimal D
  let D' := D.image (Finset.image e)
  have hpD' : D'.card = 8 := by
    rw [Finset.card_image_of_injective _ (Finset.image_injective e.injective),hcardD]
  have hD' (A : Block) (hA : A ∈ D') : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨(Finset.card_image_of_injective _ e.injective).trans (hD B hB).1,?_⟩
    intro h
    have hz : e 0 ∈ B.image e := by rwa [he.1]
    exact (hD B hB).2 ((image_contains e B 0).mp hz)
  have hside' (A : Block) (hA : A ∈ D') (B : Block)
      (hB : B ∈ insert E19InsideShared.base E19InsideShared.petals) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨A',hA',rfl⟩ := Finset.mem_image.mp hA
    have hfix : ((insert E19InsideShared.base E19InsideShared.petals).image
          (Finset.image e)) = insert E19InsideShared.base E19InsideShared.petals := by
      rw [Finset.image_insert,he.2.1,he.2.2]
    rw [← hfix] at hB
    obtain ⟨B',hB',rfl⟩ := Finset.mem_image.mp hB
    rw [preserve_inter]
    exact hside _ hA' _ hB'
  have hlin' (A : Block) (hA : A ∈ D') (B : Block) (hB : B ∈ D') (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨A',hA',rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B',hB',rfl⟩ := Finset.mem_image.mp hB
    rw [preserve_inter]
    exact hlin _ hA' _ hB' (fun h => hne (congrArg (Finset.image e) h))
  let B := fixed ++ off
  let C := fixed ++ ranksToBlocks D'
  have hB : B.map encodeBlock = start ++ xs := by
    rw [List.map_append,fixed_enc]
    congr 1
    simp only [off,List.map_map]
    calc
      _ = xs.map id := List.map_congr_left (fun m hm => encode_decode (hbound m hm))
      _ = _ := List.map_id _
  have hC : C.map encodeBlock = E19InsideFivePrefix.layout (ranked D') := by
    rw [List.map_append,fixed_enc,rank_blocks_enc]
    rfl
  have off_perm : (off.map (Finset.image e)).Perm (ranksToBlocks D') := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact hoff_nd.map (Finset.image_injective e.injective)
    · exact rank_blocks_nd _
    · rw [toFinset_image]
      ext A
      change A ∈ D' ↔ _
      exact (List.mem_toFinset.trans (rank_block_mem _ _)).symm
  have hlayout : (B.map (Finset.image e)).Perm C := by
    rw [List.map_append]
    exact (fixed_perm e he).append off_perm
  have hcounts (i : Fin 13) :
      C.countP (fun A => decide (e i ∈ A)) = B.countP (fun A => decide (i ∈ A)) := by
    rw [← hlayout.countP_eq,List.countP_map]
    apply List.countP_congr
    intro A _
    simpa only [Function.comp_apply,decide_eq_true_eq] using image_contains e A i
  have hvalid' : admissible (E19InsideFivePrefix.layout (ranked D')) = true := by
    rw [← hC,count_admissible]
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hcounts]
    exact (count_admissible B).mp (hB.symm ▸ hvalid) j
  have hdegC : C.countP (fun A => decide ((12 : Fin 13) ∈ A)) =
      B.countP (fun A => decide ((12 : Fin 13) ∈ A)) := by
    simpa only [preserves_free e he] using hcounts 12
  have hzfixed : fixed.countP (fun A => decide ((12 : Fin 13) ∈ A)) = 0 := by decide +kernel
  have hdegree' : (ranksToBlocks D').countP (fun A => decide ((12 : Fin 13) ∈ A)) = 5 := by
    change (fixed ++ ranksToBlocks D').countP (fun A => decide ((12 : Fin 13) ∈ A)) = _ at hdegC
    rw [List.countP_append,hzfixed,zero_add] at hdegC
    have hBdeg : B.countP (fun A => decide ((12 : Fin 13) ∈ A)) = 5 := by
      rw [← count_at B (12 : Fin 13),hB]
      exact hdegree
    exact hdegC.trans hBdeg
  obtain ⟨f,g,c,hgood⟩ := covered_ranked done D' hpD' hD' hside' hlin' hdegree' hvalid' hmin
  have H (A : Block) : A ∈ C ↔ ∃ D ∈ B, D.image e = A := by
    rw [← hlayout.mem_iff]
    exact List.mem_map
  rw [← hC] at hgood
  simpa only [hB] using E19InsideFiveTransport.relabel B C e H f g c hgood

end E19InsideFiveLayout
end

end E19InsideFiveHighBundle

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R3

open E19InsideFiveHighBundle.E19InsideFivePrefix

theorem need_spec :
    ∃ N : Nat → Nat → List Nat → Prop, ∀ h l xs, N h l xs = Need h l xs :=
  ⟨Need, fun _ _ _ => rfl⟩

theorem split_low : type_of% E19InsideFiveHighBundle.E19InsideFivePrefix.split_low :=
  E19InsideFiveHighBundle.E19InsideFivePrefix.split_low

theorem verified : type_of% E19InsideFiveHighBundle.E19InsideFiveTerminal.verified :=
  E19InsideFiveHighBundle.E19InsideFiveTerminal.verified

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
private theorem coverage (g0 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 320, 2560]) (g1 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 576, 1280]) (g2 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 576, 2304]) (g3 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 80, 640, 1280]) (g4 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 80, 640, 2304]) (g5 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 144, 320, 2560]) (g6 : E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 144, 576, 1280]) : Need 5 3 [] := by
  have high_10_20_160_320 : Need 1 3 [10, 20, 160, 320] := by
    apply split_high _ _ _
      [2560] [0, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact g0

  have high_10_20_160_576 : Need 1 3 [10, 20, 160, 576] := by
    apply split_high _ _ _
      [1280, 2304] [0, 0, 17] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact g1
    · exact g2

  have high_10_20_160_2112 : Need 1 3 [10, 20, 160, 2112] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_20_160_2560 : Need 1 3 [10, 20, 160, 2560] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_20_160 : Need 2 3 [10, 20, 160] := by
    apply split_high _ _ _
      [320, 576, 2112, 2560] [0, 0, 31, 7, 7, 0, 31, 0, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact high_10_20_160_320
    · exact high_10_20_160_576
    · exact high_10_20_160_2112
    · exact high_10_20_160_2560

  have high_10_20_2080 : Need 2 3 [10, 20, 2080] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_20 : Need 3 3 [10, 20] := by
    apply split_high _ _ _
      [160, 2080] [0, 1, 3, 1, 15, 1, 31, 3, 7, 1, 7, 3, 0, 1, 31, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_10_20_160
    · exact high_10_20_2080

  have high_10_36_80_640 : Need 1 3 [10, 36, 80, 640] := by
    apply split_high _ _ _
      [1280, 2304] [0, 0, 15] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact g3
    · exact g4

  have high_10_36_80_2176 : Need 1 3 [10, 36, 80, 2176] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_36_80 : Need 2 3 [10, 36, 80] := by
    apply split_high _ _ _
      [640, 2176] [0, 3, 7, 3, 0, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_10_36_80_640
    · exact high_10_36_80_2176

  have high_10_36_144_320 : Need 1 3 [10, 36, 144, 320] := by
    apply split_high _ _ _
      [2560] [0, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact g5

  have high_10_36_144_576 : Need 1 3 [10, 36, 144, 576] := by
    apply split_high _ _ _
      [1280] [0, 419, 879] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact g6

  have high_10_36_144_768 : Need 1 3 [10, 36, 144, 768] := by
    apply split_high _ _ _
      [] [7, 1631, 471] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_36_144_2560 : Need 1 3 [10, 36, 144, 2560] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_36_144 : Need 2 3 [10, 36, 144] := by
    apply split_high _ _ _
      [320, 576, 768, 2560] [0, 0, 0, 7, 7, 1631, 419, 0, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact high_10_36_144_320
    · exact high_10_36_144_576
    · exact high_10_36_144_768
    · exact high_10_36_144_2560

  have high_10_36_640_1280 : Need 1 3 [10, 36, 640, 1280] := by
    apply split_high _ _ _
      [] [383, 863] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_36_640 : Need 2 3 [10, 36, 640] := by
    apply split_high _ _ _
      [1280] [7, 7, 0, 383, 863, 419, 15] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_10_36_640_1280

  have high_10_36_2176 : Need 2 3 [10, 36, 2176] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_36 : Need 3 3 [10, 36] := by
    apply split_high _ _ _
      [80, 144, 640, 2176] [0, 0, 863, 3, 3, 15, 15, 0, 3, 7, 7, 7, 3, 383, 863, 0, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact high_10_36_80
    · exact high_10_36_144
    · exact high_10_36_640
    · exact high_10_36_2176

  have high_10_48_192_768 : Need 1 3 [10, 48, 192, 768] := by
    apply split_high _ _ _
      [] [7, 383] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_48_192 : Need 2 3 [10, 48, 192] := by
    apply split_high _ _ _
      [768] [3, 15, 0, 7, 7, 383, 383, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_10_48_192_768

  have high_10_48_640_1280 : Need 1 3 [10, 48, 640, 1280] := by
    apply split_high _ _ _
      [] [383] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_48_640 : Need 2 3 [10, 48, 640] := by
    apply split_high _ _ _
      [1280] [7, 7, 0, 383, 383, 15] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_10_48_640_1280

  have high_10_48 : Need 3 3 [10, 48] := by
    apply split_high _ _ _
      [192, 640] [1, 31, 0, 3, 3, 15, 15, 0, 3, 7, 7, 7, 3, 383, 383, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_10_48_192
    · exact high_10_48_640

  have high_10_160_320 : Need 2 3 [10, 160, 320] := by
    apply split_high _ _ _
      [] [15, 15, 7, 7, 383, 383, 7] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_160_576_1280 : Need 1 3 [10, 160, 576, 1280] := by
    apply split_high _ _ _
      [] [383] (by decide +kernel)
    intro m hm
    simp at hm

  have high_10_160_576 : Need 2 3 [10, 160, 576] := by
    apply split_high _ _ _
      [1280] [7, 7, 0, 383, 383, 17] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_10_160_576_1280

  have high_10_160 : Need 3 3 [10, 160] := by
    apply split_high _ _ _
      [320, 576] [3, 3, 0, 15, 15, 0, 31, 7, 7, 7, 7, 383, 383, 31, 383, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_10_160_320
    · exact high_10_160_576

  have high_10 : Need 4 3 [10] := by
    apply split_high _ _ _
      [20, 36, 48, 160] [0, 0, 0, 1, 1, 31, 31, 0, 1, 3, 3, 3, 1, 15, 15, 15, 1, 31, 3, 7, 7, 7, 1, 7, 3, 383, 383, 1, 31, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact high_10_20
    · exact high_10_36
    · exact high_10_48
    · exact high_10_160

  have high_40_80_640_1280 : Need 1 3 [40, 80, 640, 1280] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_40_80_640 : Need 2 3 [40, 80, 640] := by
    apply split_high _ _ _
      [1280] [7, 7, 0, 383, 15] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_40_80_640_1280

  have high_40_80 : Need 3 3 [40, 80] := by
    apply split_high _ _ _
      [640] [31, 31, 3, 3, 15, 15, 0, 3, 7, 7, 7, 3, 383, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_40_80_640

  have high_40_144_320 : Need 2 3 [40, 144, 320] := by
    apply split_high _ _ _
      [] [15, 15, 7, 7, 383, 7] (by decide +kernel)
    intro m hm
    simp at hm

  have high_40_144_576_1280 : Need 1 3 [40, 144, 576, 1280] := by
    apply split_high _ _ _
      [] [] (by decide +kernel)
    intro m hm
    simp at hm

  have high_40_144_576 : Need 2 3 [40, 144, 576] := by
    apply split_high _ _ _
      [1280] [7, 7, 0, 383, 111] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    exact high_40_144_576_1280

  have high_40_144 : Need 3 3 [40, 144] := by
    apply split_high _ _ _
      [320, 576] [3, 3, 0, 15, 15, 0, 32, 7, 7, 7, 7, 383, 32, 383, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_40_144_320
    · exact high_40_144_576

  have high_40_640 : Need 3 3 [40, 640] := by
    apply split_high _ _ _
      [] [7, 7, 7, 7, 255, 383, 95, 255, 15] (by decide +kernel)
    intro m hm
    simp at hm

  have high_40 : Need 4 3 [40] := by
    apply split_high _ _ _
      [80, 144, 640] [1, 1, 0, 31, 31, 0, 95, 3, 3, 3, 3, 15, 15, 15, 15, 0, 3, 7, 7, 7, 7, 7, 3, 383, 95, 383, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact high_40_80
    · exact high_40_144
    · exact high_40_640

  have high : Need 5 3 [] := by
    apply split_high _ _ _
      [10, 40] [0, 767, 0, 0, 95, 95, 0, 0, 1, 1, 1, 0, 31, 31, 31, 0, 95, 1, 3, 3, 3, 0, 3, 1, 15, 15, 15, 0, 15, 1, 31, 3, 7, 7, 7, 0, 7, 1, 7, 3, 383, 0, 95, 1, 31, 3, 15, 7] (by decide +kernel)
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact high_10
    · exact high_40
  exact high

def H1 : Prop := E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 320, 2560] ∧ E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 576, 1280]
def H2 : Prop := E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 20, 160, 576, 2304] ∧ E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 80, 640, 1280]
def H3 : Prop := E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 80, 640, 2304] ∧ E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 144, 320, 2560]
def H4 : Prop := E19InsideFiveHighBundle.E19InsideFivePrefix.Need 0 3 [10, 36, 144, 576, 1280]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  rintro ⟨g0,g1⟩ ⟨g2,g3⟩ ⟨g4,g5⟩ g6
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3

  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.of_inside_pair_certificates 5
  intro G hm hvalid hdegree
  exact E19InsideFiveHighBundle.E19InsideFiveLayout.close (coverage g0 g1 g2 g3 g4 g5 g6) G hm hvalid hdegree

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R3
