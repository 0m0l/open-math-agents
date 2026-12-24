import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Split a larger inside star by the degree of its point outside the support. -/
section
/- Label an outside degree-five star by its center, five pairs, and two unused points. -/

open Finset
open scoped Classical

namespace E19StarNormalize

private abbrev Block := Finset (Fin 13)
private abbrev Coordinates := Unit ⊕ ((Fin 5 × Fin 2) ⊕ Fin 2)

private def point : Coordinates → Fin 13
  | .inl _ => 0
  | .inr (.inl (i,j)) => ⟨1+2*i.val+j.val,by omega⟩
  | .inr (.inr i) => ⟨11+i.val,by omega⟩

theorem point_injective : Function.Injective point := by
  intro x y h
  have hh := congrArg Fin.val h
  cases x with
  | inl u =>
    cases y with
    | inl w => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr y =>
      cases y with
      | inl a =>
        change 0 = 1+2*a.1.val+a.2.val at hh
        omega
      | inr i =>
        change 0 = 11+i.val at hh
        omega
  | inr x =>
    cases x with
    | inl a =>
      cases y with
      | inl _ =>
        change 1+2*a.1.val+a.2.val = 0 at hh
        omega
      | inr y =>
        cases y with
        | inl b =>
          change 1+2*a.1.val+a.2.val = 1+2*b.1.val+b.2.val at hh
          have ha := a.2.isLt
          have hb := b.2.isLt
          have hj : a.1 = b.1 := Fin.ext (by omega)
          have hk : a.2 = b.2 := Fin.ext (by omega)
          exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext hj hk)
        | inr j =>
          change 1+2*a.1.val+a.2.val = 11+j.val at hh
          have ha := a.1.isLt
          have hb := a.2.isLt
          omega
    | inr i =>
      cases y with
      | inl _ =>
        change 11+i.val = 0 at hh
        omega
      | inr y =>
        cases y with
        | inl b =>
          change 11+i.val = 1+2*b.1.val+b.2.val at hh
          have ha := b.1.isLt
          have hb := b.2.isLt
          omega
        | inr j =>
          change 11+i.val = 11+j.val at hh
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

private noncomputable def coord : Coordinates ≃ Fin 13 :=
  Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr ⟨point_injective,by decide⟩)

private def petal (i : Fin 5) : Block := {0, point (.inr (.inl (i,0))),point (.inr (.inl (i,1)))}

set_option maxHeartbeats 1500000 in
theorem label (S : Finset Block) (v : Fin 13) (h5 : S.card = 5)
    (hu : (S.biUnion id).card = 11)
    (hS : ∀ A ∈ S, A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13, e 0 = v ∧ S = univ.image (fun i => (petal i).image e) := by
  let p : Fin 5 ≃ ↑S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h5])).symm
  let tail (i : Fin 5) := (p i).1.erase v
  have htail (i : Fin 5) : (tail i).card = 2 := by
    rw [show tail i = (p i).1.erase v from rfl,card_erase_of_mem (hS _ (p i).2).2,(hS _ (p i).2).1]
  let pair (i : Fin 5) : Fin 2 ≃ ↑(tail i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,htail])).symm
  let W := (univ : Finset (Fin 13)) \ S.biUnion id
  have hW : W.card = 2 := by simp [W,card_sdiff_of_subset (subset_univ (S.biUnion id)),hu]
  let rest : Fin 2 ≃ ↑W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hW])).symm
  have hv : v ∈ S.biUnion id :=
    mem_biUnion.mpr ⟨(p 0).1,(p 0).2,(hS _ (p 0).2).2⟩
  have hpart (i : Fin 5) (j : Fin 2) : (pair i j).1 ∈ (p i).1 :=
    (mem_erase.mp (pair i j).2).2
  have hnot (i : Fin 5) (j : Fin 2) : (pair i j).1 ≠ v :=
    (mem_erase.mp (pair i j).2).1
  have hU (i : Fin 5) (j : Fin 2) : (pair i j).1 ∈ S.biUnion id :=
    mem_biUnion.mpr ⟨(p i).1,(p i).2,hpart i j⟩
  have hrest (i : Fin 2) : (rest i).1 ∉ S.biUnion id := (mem_sdiff.mp (rest i).2).2
  let f : Coordinates → Fin 13
    | .inl _ => v
    | .inr (.inl (i,j)) => (pair i j).1
    | .inr (.inr i) => (rest i).1
  have hf : Function.Injective f := by
    intro x y he
    rcases x with a | (⟨i,j⟩ | a) <;> rcases y with c | (⟨k,t⟩ | c)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact False.elim (hnot k t he.symm)
    · change v = (rest c).1 at he
      exact False.elim (hrest c (he ▸ hv))
    · exact False.elim (hnot i j he)
    · by_cases hik : i = k
      · subst k
        have hjt := (pair i).injective (Subtype.ext he)
        subst t
        rfl
      · have hne : (p i).1 ≠ (p k).1 := fun h => hik (p.injective (Subtype.ext h))
        change (pair i j).1 = (pair k t).1 at he
        have hI : ({v,(pair i j).1} : Block) ⊆ (p i).1 ∩ (p k).1 :=
          insert_subset (mem_inter.mpr ⟨(hS _ (p i).2).2,(hS _ (p k).2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpart i j,he.symm ▸ hpart k t⟩))
        have hle := (card_le_card hI).trans (hlin _ (p i).2 _ (p k).2 hne)
        rw [card_pair (hnot i j).symm] at hle
        omega
    · change (pair i j).1 = (rest c).1 at he
      exact False.elim (hrest c (he ▸ hU i j))
    · change (rest a).1 = v at he
      exact False.elim (hrest a (he.symm ▸ hv))
    · change (rest a).1 = (pair k t).1 at he
      exact False.elim (hrest a (he.symm ▸ hU k t))
    · exact congrArg (Sum.inr ∘ Sum.inr) (rest.injective (Subtype.ext he))
  let e := coord.symm.trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by decide⟩))
  have he (x : Coordinates) : e (point x) = f x :=
    congrArg (fun x => f x) (coord.symm_apply_apply x)
  have hcenter : e 0 = v := he (.inl ())
  have hblock (i : Fin 5) : (petal i).image e = (p i).1 := by
    have hset : (petal i).image e = {v,(pair i 0).1,(pair i 1).1} := by
      simp only [petal,image_insert,image_singleton,hcenter,he,f]
    rw [hset]
    apply eq_of_subset_of_card_le
    · exact insert_subset (hS _ (p i).2).2
        (insert_subset (hpart i 0) (singleton_subset_iff.mpr (hpart i 1)))
    · have hne : (pair i 0).1 ≠ (pair i 1).1 := fun h =>
        (by decide : (0 : Fin 2) ≠ 1) ((pair i).injective (Subtype.ext h))
      rw [(hS _ (p i).2).1,card_insert_of_notMem,card_pair hne]
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨(hnot i 0).symm,(hnot i 1).symm⟩
  refine ⟨e,hcenter,?_⟩
  ext A
  simp only [mem_image,mem_univ,true_and,hblock]
  exact ⟨fun h => ⟨p.symm ⟨A,h⟩,congrArg Subtype.val (p.apply_symm_apply ⟨A,h⟩)⟩,
    fun ⟨i,hi⟩ => hi ▸ (p i).2⟩

end E19StarNormalize
end
section
/- Normalize an inside star by temporarily removing one point of its four-set. -/

open Finset
open scoped Classical
open E19StarNormalize

namespace E19StarInsideNormalize

private def freePoint (i : Fin 2) : Fin 13 := point (.inr (.inr i))

set_option maxHeartbeats 1300000 in
theorem normalize
    (S : Finset Block) (v : Fin 13) (hS5 : S.card = 5) (hspan : (S.biUnion id).card = 12)
    (b : Block) (hb : b ∈ S) (hb4 : b.card = 4) (hvb : v ∈ b)
    (hS : ∀ A ∈ S, A ≠ b → A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (e : Fin 13 ≃ Fin 13) (i : Fin 5) (j : Fin 2),
      e 0 = v ∧
      b = insert (e (freePoint j)) ((petal i).image e) ∧
      S.erase b = ((univ : Finset (Fin 5)).erase i).image (fun k => (petal k).image e) := by
  have htail : (b.erase v).card = 3 := by rw [card_erase_of_mem hvb,hb4]
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [htail]; decide : 0 < (b.erase v).card)
  obtain ⟨hxv,hxb⟩ := mem_erase.mp hx
  let B := b.erase x
  let U := S.erase b
  let T := insert B U
  have hB3 : B.card = 3 := by rw [show B = b.erase x from rfl,card_erase_of_mem hxb,hb4]
  have hvB : v ∈ B := mem_erase.mpr ⟨hxv.symm,hvb⟩
  have hU (A : Block) (hA : A ∈ U) : A ∈ S ∧ A ≠ b := (mem_erase.mp hA).symm
  have hxU (A : Block) (hA : A ∈ U) : x ∉ A := by
    intro hxA
    obtain ⟨hAS,hne⟩ := hU A hA
    have htwo : ({x,v} : Block) ⊆ A ∩ b :=
      insert_subset (mem_inter.mpr ⟨hxA,hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hS A hAS hne).2,hvb⟩))
    have hh := (card_le_card htwo).trans (hlin A hAS b hb hne)
    rw [card_pair hxv] at hh
    omega
  have hBU : B ∉ U := by
    intro h
    obtain ⟨hBS,hne⟩ := hU B h
    have hsub : B ⊆ b := erase_subset _ _
    have hcard := hlin B hBS b hb hne
    rw [inter_eq_left.mpr hsub,hB3] at hcard
    omega
  have hT5 : T.card = 5 := by
    change (insert B (S.erase b)).card = 5
    rw [card_insert_of_notMem hBU,card_erase_of_mem hb,hS5]
  have hT (A : Block) (hA : A ∈ T) : A.card = 3 ∧ v ∈ A := by
    rcases mem_insert.mp hA with rfl | hU'
    · exact ⟨hB3,hvB⟩
    · exact hS A (hU A hU').1 (hU A hU').2
  have hlinT (A : Block) (hA : A ∈ T) (C : Block) (hC : C ∈ T) (hne : A ≠ C) :
      (A ∩ C).card ≤ 1 := by
    rcases mem_insert.mp hA with rfl | hAU
    · have hCU := (mem_insert.mp hC).resolve_left (Ne.symm hne)
      exact (card_le_card (inter_subset_inter (erase_subset x b) subset_rfl)).trans
        (hlin b hb C (hU C hCU).1 (hU C hCU).2.symm)
    · rcases mem_insert.mp hC with rfl | hCU
      · exact (card_le_card (inter_subset_inter subset_rfl (erase_subset x b))).trans
          (hlin A (hU A hAU).1 b hb (hU A hAU).2)
      · exact hlin A (hU A hAU).1 C (hU C hCU).1 hne
  have hxSpan : x ∈ S.biUnion id := mem_biUnion.mpr ⟨b,hb,hxb⟩
  have hTspan : T.biUnion id = (S.biUnion id).erase x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      rcases mem_insert.mp hA with rfl | hAU
      · obtain ⟨hyx,hyb⟩ := mem_erase.mp hyA
        exact mem_erase.mpr ⟨hyx,mem_biUnion.mpr ⟨b,hb,hyb⟩⟩
      · exact mem_erase.mpr ⟨fun he => hxU A hAU (he ▸ hyA),
          mem_biUnion.mpr ⟨A,(hU A hAU).1,hyA⟩⟩
    · rintro hy
      obtain ⟨hyx,hy⟩ := mem_erase.mp hy
      obtain ⟨A,hAS,hyA⟩ := mem_biUnion.mp hy
      by_cases hAb : A = b
      · subst A
        exact mem_biUnion.mpr ⟨B,mem_insert_self _ _,mem_erase.mpr ⟨hyx,hyA⟩⟩
      · exact mem_biUnion.mpr ⟨A,mem_insert_of_mem (mem_erase.mpr ⟨hAb,hAS⟩),hyA⟩
  have hT11 : (T.biUnion id).card = 11 := by rw [hTspan,card_erase_of_mem hxSpan,hspan]
  obtain ⟨e,he0,heT⟩ := E19StarNormalize.label T v hT5 hT11 hT hlinT
  let f (k : Fin 5) := (petal k).image e
  obtain ⟨i,_,hi⟩ : ∃ i ∈ (univ : Finset (Fin 5)), f i = B :=
    mem_image.mp (heT ▸ mem_insert_self B U)
  have hxfree : ∃ j, e (freePoint j) = x := by
    have hnot : x ∉ T.biUnion id := by rw [hTspan]; exact notMem_erase _ _
    obtain ⟨c,hc⟩ := coord.surjective (e.symm x)
    have hx' : e (point c) = x := by
      change e (coord c) = x
      rw [hc,e.apply_symm_apply]
    rcases c with u | (⟨k,t⟩ | j)
    · exact False.elim (hxv (hx'.symm.trans he0))
    · have hmem : point (.inr (.inl (k,t))) ∈ petal k := by
        fin_cases t <;> simp [petal]
      have hfk : f k ∈ T := by rw [heT]; exact mem_image_of_mem _ (mem_univ k)
      exact False.elim (hnot (mem_biUnion.mpr ⟨f k,hfk,hx' ▸ mem_image_of_mem e hmem⟩))
    · exact ⟨j,hx'⟩
  obtain ⟨j,hj⟩ := hxfree
  refine ⟨e,i,j,he0,?_ ,?_⟩
  · change b = insert (e (freePoint j)) (f i)
    rw [hj,hi]
    exact (insert_erase hxb).symm
  · have hf : Function.Injective f := by
      intro k l h
      have hp : petal k = petal l := image_inj e.injective |>.mp h
      have hk : point (.inr (.inl (k,0))) ∈ petal l := hp ▸ (by simp [petal])
      rcases mem_insert.mp hk with hz | hk
      · have hz' : (Sum.inr (.inl (k,0)) : Coordinates) = Sum.inl () := point_injective hz
        cases hz'
      · rcases mem_insert.mp hk with he | he
        · simpa using point_injective he
        · have hh := point_injective (mem_singleton.mp he)
          simp at hh
    have herase : T.erase B = U := by simp [T,hBU]
    have heT' : T = univ.image f := heT
    change U = ((univ : Finset (Fin 5)).erase i).image f
    rw [← herase,heT',← hi]
    exact (Finset.image_erase hf _ _).symm

end E19StarInsideNormalize
end
section
/- Choose fixed coordinates for the unique four-set and the four inside-star triples. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideNormalize

namespace E19StarInsideCanon

private def base : Block := insert (freePoint 0) (petal 0)

private def petals : Finset Block := ((univ : Finset (Fin 5)).erase 0).image petal

private noncomputable def permute (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) : Fin 13 ≃ Fin 13 :=
  coord.symm.trans ((Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (Equiv.prodCongr s (Equiv.refl (Fin 2))) t)).trans coord)

private theorem permute_center (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) :
    permute s t 0 = 0 := by
  change permute s t (coord (.inl ())) = coord (.inl ())
  simp [permute]

private theorem permute_free (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (j : Fin 2) :
    permute s t (freePoint j) = freePoint (t j) := by
  change permute s t (coord (.inr (.inr j))) = coord (.inr (.inr (t j)))
  simp [permute]

private theorem permute_pair (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (i : Fin 5) (j : Fin 2) :
    permute s t (point (.inr (.inl (i,j)))) = point (.inr (.inl (s i,j))) := by
  change permute s t (coord (.inr (.inl (i,j)))) = coord (.inr (.inl (s i,j)))
  simp [permute]

private theorem permute_petal (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (i : Fin 5) :
    (petal i).image (permute s t) = petal (s i) := by
  simp only [petal,image_insert,image_singleton,permute_center,permute_pair]

theorem canonical
    (S : Finset Block) (v : Fin 13) (hS5 : S.card = 5) (hspan : (S.biUnion id).card = 12)
    (b : Block) (hb : b ∈ S) (hb4 : b.card = 4) (hvb : v ∈ b)
    (hS : ∀ A ∈ S, A ≠ b → A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13, e 0 = v ∧ base.image e = b ∧
      petals.image (Finset.image e) = S.erase b := by
  obtain ⟨e,i,j,he0,hb',hS'⟩ := normalize S v hS5 hspan b hb hb4 hvb hS hlin
  let s := Equiv.swap 0 i
  let t := Equiv.swap 0 j
  let p := permute s t
  have hs0 : s 0 = i := Equiv.swap_apply_left _ _
  have ht0 : t 0 = j := Equiv.swap_apply_left _ _
  let f := p.trans e
  have hf : (Finset.image f : Block → Block) = Finset.image e ∘ Finset.image p := by
    funext A
    change A.image (fun x => e (p x)) = (A.image p).image e
    rw [image_image]
    rfl
  refine ⟨f,?_,?_,?_⟩
  · change e (p 0) = v
    rw [show p 0 = 0 from permute_center _ _,he0]
  · rw [hf,Function.comp_apply]
    have hbp : base.image p = insert (freePoint j) (petal i) := by
      simp only [base,p,image_insert,permute_free,permute_petal,hs0,ht0]
    rw [hbp,image_insert,← hb']
  · rw [hf,← image_image,hS']
    have hpe : petals.image (Finset.image p) = ((univ : Finset (Fin 5)).erase i).image petal := by
      rw [petals,image_image]
      have hmap : Finset.image p ∘ petal = petal ∘ s := by
        funext k
        exact permute_petal s t k
      rw [hmap,← image_image,Finset.image_erase s.injective]
      rw [image_univ_of_surjective s.surjective,hs0]
    rw [hpe,image_image]
    rfl

end E19StarInsideCanon
end
section
/- Test intersections of encoded blocks during the exact layout search. -/

open Finset

namespace E19H3Case5BitPartition

private abbrev Block := Finset (Fin 13)

private def blockPoints (A : Block) : List (Fin 13) :=
  (List.finRange 13).filter (fun i => decide (i ∈ A))

private def encodePoints : List (Fin 13) → Nat
  | [] => 0
  | i :: tail => (2 ^ i.val) ||| encodePoints tail

private def encodeBlock (A : Block) : Nat := encodePoints (blockPoints A)

private theorem testBit_encodePoints (l : List (Fin 13)) (n : Nat) :
    (encodePoints l).testBit n = decide (∃ v ∈ l, v.val = n) := by
  induction l with
  | nil => simp [encodePoints]
  | cons v l ih =>
    simp [encodePoints, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons,
      or_and_right, exists_or]

private theorem mem_blockPoints (v : Fin 13) (A : Block) : v ∈ blockPoints A ↔ v ∈ A := by
  simp [blockPoints]

private theorem testBit_encodeBlock (A : Block) (n : Nat) :
    (encodeBlock A).testBit n = decide (∃ v ∈ A, v.val = n) := by
  simp only [encodeBlock, testBit_encodePoints, mem_blockPoints]

private theorem encodeBlock_inter (A B : Block) : encodeBlock A &&& encodeBlock B = encodeBlock (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, testBit_encodeBlock, testBit_encodeBlock, testBit_encodeBlock, ← Bool.decide_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨v,hv,hvi⟩,⟨w,hw,hwi⟩⟩
    have hx : v = w := Fin.ext (hvi.trans hwi.symm)
    exact ⟨v,mem_inter.mpr ⟨hv,hx.symm ▸ hw⟩,hvi⟩
  · rintro ⟨v,hv,hi⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact ⟨⟨v,ha,hi⟩,⟨v,hb,hi⟩⟩

private def compatible (a b : Nat) : Bool :=
  let common := a &&& b
  (common &&& (common-1)) == 0

theorem compatible_of_linear (A B : Block) (h : (A ∩ B).card ≤ 1) :
    compatible (encodeBlock A) (encodeBlock B) = true := by
  unfold compatible
  rw [encodeBlock_inter]
  apply beq_iff_eq.mpr
  have hsize : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 := by omega
  rcases hsize with h0 | h1
  · rw [card_eq_zero.mp h0]
    decide
  · obtain ⟨v,hv⟩ := card_eq_one.mp h1
    have hv' : encodeBlock {v} = 2 ^ v.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_encodeBlock, Nat.testBit_two_pow]
    rw [hv,hv']
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : v.val = i
    · simp [hi]
    · simp [hi]

private theorem filter_blockPoints (A S : Block) (hsub : A ⊆ S) :
    (blockPoints S).filter (fun v => decide (v ∈ A)) = blockPoints A := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  rw [← Bool.decide_and]
  congr 1
  exact propext ⟨And.left, fun h => ⟨h,hsub h⟩⟩

private theorem blockPoints_card (A : Block) : (blockPoints A).length = A.card := by
  have he : (blockPoints A).toFinset = A := by
    ext v
    simp only [List.mem_toFinset, mem_blockPoints]
  have hn : (blockPoints A).Nodup := (List.nodup_finRange 13).filter _
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

private theorem filter_difference (A S : Block) :
    (blockPoints S).filter (fun v => !(List.contains (blockPoints A) v)) = blockPoints (S \ A) := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h : (List.finRange 13 |>.filter fun i => decide (i ∈ A)).contains v = decide (v ∈ A) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [h]
  by_cases ha : v ∈ A <;> by_cases hs : v ∈ S <;> simp [ha,hs,mem_sdiff]

private def bitSplits (used : List Nat) (support : List (Fin 13)) : List (Nat × Nat) :=
  (support.sublistsLen 3).filterMap fun A =>
    let B := support.filter fun v => !A.contains v
    let a := encodePoints A
    let b := encodePoints B
    if used.all (fun x => compatible x a && compatible x b) then some (a,b) else none

theorem bitSplits_of_split (used : List Block) (S A B : Block)
    (hsub : A ⊆ S) (hA : A.card = 3) (hB : S \ A = B)
    (hlin : ∀ X ∈ used, (X ∩ A).card ≤ 1 ∧ (X ∩ B).card ≤ 1) :
    (encodeBlock A, encodeBlock B) ∈ bitSplits (used.map encodeBlock) (blockPoints S) := by
  have hsublist : List.Sublist (blockPoints A) (blockPoints S) := by
    rw [← filter_blockPoints _ _ hsub]
    exact List.filter_sublist
  have hmem : blockPoints A ∈ (blockPoints S).sublistsLen 3 :=
    List.mem_sublistsLen.mpr ⟨hsublist, (blockPoints_card A).trans hA⟩
  apply List.mem_filterMap.mpr
  refine ⟨blockPoints A,hmem,?_⟩
  simp only [filter_difference, hB]
  have hall : (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    exact Bool.and_eq_true_iff.mpr
      ⟨compatible_of_linear _ _ (hlin X hX).1, compatible_of_linear _ _ (hlin X hX).2⟩
  change (if (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B))
      then some (encodeBlock A,encodeBlock B) else none) = some (encodeBlock A,encodeBlock B)
  rw [if_pos hall]

end E19H3Case5BitPartition
end
section
/- Enumerate linear partitions of paired triple colors, up to block order. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition

namespace E19TwelvePartition

theorem point_test (B : Block) (v : Fin 13) :
    (encodeBlock B).testBit v.val = decide (v ∈ B) := by
  have he (ps : List (Fin 13)) :
      (encodePoints ps).testBit v.val = decide (v ∈ ps) := by
    induction ps with
    | nil => simp [encodePoints]
    | cons p ps ih =>
      simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,Fin.ext_iff,eq_comm]
  rw [encodeBlock,he]
  simp [blockPoints]

private def pairs (used : List Nat) (S : Block) : List (Nat × Nat) :=
  (bitSplits used (blockPoints S)).filter fun (a,_) =>
    match (blockPoints S).head? with
    | some v => a.testBit v.val
    | none => false

private def partitions (used : List Nat) : List Block → List (List Nat)
  | [] => [used]
  | S :: tail => (pairs used S).flatMap fun (a,b) =>
      partitions (used ++ [a,b]) tail

private structure Split where
  first : Block
  second : Block
  firstThree : first.card = 3
  secondThree : second.card = 3
  disjoint : Disjoint first second

private def Split.support (s : Split) : Block := s.first ∪ s.second

private def Split.blocks (s : Split) : List Block := [s.first,s.second]

private theorem pair_mem (used : List Block) (s : Split)
    (v : Fin 13) (hv : (blockPoints s.support).head? = some v) (hvA : v ∈ s.first)
    (hl : ∀ X ∈ used, (X ∩ s.first).card ≤ 1 ∧ (X ∩ s.second).card ≤ 1) :
    (encodeBlock s.first,encodeBlock s.second) ∈ pairs (used.map encodeBlock) s.support := by
  have hd : s.support \ s.first = s.second := by
    ext x
    simp only [Split.support,mem_sdiff,mem_union]
    exact ⟨fun ⟨h,hn⟩ => h.resolve_left hn,
      fun h => ⟨Or.inr h,fun ha => disjoint_left.mp s.disjoint ha h⟩⟩
  have hm := bitSplits_of_split used s.support s.first s.second
    (show s.first ⊆ s.support from subset_union_left) s.firstThree hd hl
  exact List.mem_filter.mpr ⟨hm,by simp [hv,point_test,hvA]⟩

set_option maxHeartbeats 1200000 in
theorem partitions_complete (ss : List Split) (used : List Block)
    (hlin : (used ++ ss.flatMap Split.blocks).Pairwise (fun X Y => (X ∩ Y).card ≤ 1)) :
    ∃ blocks : List Block, blocks.Perm (used ++ ss.flatMap Split.blocks) ∧
      blocks.map encodeBlock ∈ partitions (used.map encodeBlock) (ss.map Split.support) := by
  induction ss generalizing used with
  | nil =>
    exact ⟨used,by simp,by simp [partitions]⟩
  | cons s ss ih =>
    let tail := ss.flatMap Split.blocks
    have hfull : (used ++ s.first :: s.second :: tail).Pairwise
        (fun X Y => (X ∩ Y).card ≤ 1) := hlin
    have hswap : (used ++ s.second :: s.first :: tail).Perm
        (used ++ s.first :: s.second :: tail) :=
      (List.Perm.swap s.first s.second tail).append_left used
    have hrev := hswap.symm.pairwise hfull (fun {_ _} h => by simpa [inter_comm] using h)
    have hpoint : ∃ v, (blockPoints s.support).head? = some v ∧ v ∈ s.support := by
      cases he : (blockPoints s.support).head? with
      | none =>
        have he' := List.head?_eq_none_iff.mp he
        obtain ⟨v,hv⟩ := card_pos.mp (by rw [s.firstThree]; decide : 0 < s.first.card)
        have hmem : v ∈ blockPoints s.support := by simp [blockPoints,Split.support,hv]
        rw [he'] at hmem
        exact False.elim (List.not_mem_nil hmem)
      | some v =>
        have hmem := List.mem_of_mem_head? (show v ∈ (blockPoints s.support).head?
          from he ▸ Option.mem_def.mpr rfl)
        exact ⟨v,rfl,by simpa [blockPoints] using hmem⟩
    obtain ⟨v,hv0,hv⟩ := hpoint
    rcases mem_union.mp hv with hvA | hvB
    · have hl (X : Block) (hX : X ∈ used) :
          (X ∩ s.first).card ≤ 1 ∧ (X ∩ s.second).card ≤ 1 := by
        have hh := (List.pairwise_append.mp hfull).2.2
        exact ⟨hh X hX _ (by simp),hh X hX _ (by simp)⟩
      obtain ⟨blocks,hperm,hmem⟩ := ih (used ++ [s.first,s.second])
        (by simpa [tail,List.append_assoc] using hfull)
      refine ⟨blocks,by simpa [tail,Split.blocks,List.append_assoc] using hperm,?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨_,pair_mem used s v hv0 hvA hl,by simpa only [List.map_append,List.map_cons,List.map_nil] using hmem⟩
    · let t : Split := ⟨s.second,s.first,s.secondThree,s.firstThree,s.disjoint.symm⟩
      have ht : t.support = s.support := union_comm _ _
      have htv : (blockPoints t.support).head? = some v := ht.symm ▸ hv0
      have hl (X : Block) (hX : X ∈ used) :
          (X ∩ t.first).card ≤ 1 ∧ (X ∩ t.second).card ≤ 1 := by
        have hh := (List.pairwise_append.mp hrev).2.2
        exact ⟨hh X hX _ (by simp [t]),hh X hX _ (by simp [t])⟩
      obtain ⟨blocks,hperm,hmem⟩ := ih (used ++ [t.first,t.second])
        (by simpa [t,tail,List.append_assoc] using hrev)
      have hs : blocks.Perm (used ++ s.second :: s.first :: tail) := by
        simpa [t,tail,List.append_assoc] using hperm
      refine ⟨blocks,hs.trans hswap,?_⟩
      apply List.mem_flatMap.mpr
      have hp := pair_mem used t v htv hvB hl
      rw [ht] at hp
      exact ⟨_,hp,by simpa only [List.map_append,List.map_cons,List.map_nil] using hmem⟩

end E19TwelvePartition
end
section
/- A packed layout key preserves the order and contents of its block masks. -/

open E19H3Case5BitPartition

namespace E19TwelveLayoutKey

private def code (blocks : List Nat) : Nat :=
  blocks.foldr (fun b rest => b ||| (rest <<< 13)) 0

theorem mask_bound (B : Block) : encodeBlock B < 2^13 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold encodeBlock
  induction blockPoints B with
  | nil => simp [encodePoints]
  | cons v vs ih =>
    have hne : v.val ≠ i := Nat.ne_of_lt (v.isLt.trans_le hi)
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,hne,ih]

private theorem code_cons (a : Nat) (as : List Nat) (ha : a < 2^13) :
    code (a :: as) = code as * 8192 + a := by
  change a ||| (code as <<< 13) = _
  rw [Nat.lor_comm,← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq]

theorem injective_of_length (as bs : List Nat) (hl : as.length = bs.length)
    (ha : ∀ a ∈ as, a < 2^13) (hb : ∀ b ∈ bs, b < 2^13)
    (h : code as = code bs) : as = bs := by
  induction as generalizing bs with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h1 := ha a (List.mem_cons_self ..)
      have h2 := hb b (List.mem_cons_self ..)
      rw [code_cons a as h1,code_cons b bs h2] at h
      have hab : a = b := by omega
      have htail : code as = code bs := by omega
      have he := ih bs (by simpa using hl)
        (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) htail
      rw [hab,he]

end E19TwelveLayoutKey
end
section
/- Normalize the four-set after labeling an outside star. -/

open Finset E19StarNormalize
open E19H3Case5BitPartition (blockPoints encodePoints encodeBlock)

namespace E19StarCanonBase

private def base : Fin 3 → Block
  | 0 => {1,3,5,7}
  | 1 => {1,3,5,11}
  | _ => {1,3,11,12}

private def front (i : Fin 5) : Fin 13 := point (.inr (.inl (i,0)))
private def back (i : Fin 5) : Fin 13 := point (.inr (.inl (i,1)))

private def hit (B : Block) (i : Fin 5) : Bool := decide (front i ∈ B ∨ back i ∈ B)

private def pair (B : Block) (i : Fin 5) : List (Fin 13) :=
  if back i ∈ B then [back i,front i] else [front i,back i]

private def ordered (B : Block) : List (Fin 13) :=
  let ps := List.finRange 5
  [0] ++ ((ps.filter (hit B)) ++ ps.filter (fun i => !(hit B i))).flatMap (pair B) ++
    (if 12 ∈ B then [12,11] else [11,12])

private def relabel (B : Block) (i : Fin 13) : Fin 13 := (ordered B).getD i.val 0

private def star : Finset Block := univ.image petal

private def Good (B : Block) : Prop :=
  B.card = 4 → 0 ∉ B → (∀ i, (B ∩ petal i).card ≤ 1) →
  (ordered B).length = 13 ∧ (ordered B).Nodup ∧ relabel B 0 = 0 ∧
    (∀ i, (petal i).image (relabel B) ∈ star) ∧
    ∃ j : Fin 3, (base j).image (relabel B) = B

private instance (B : Block) : Decidable (Good B) := by
  unfold Good
  infer_instance

private def decode (k : Nat) : Block := univ.filter (fun i => k.testBit i.val)

theorem decode_card (m : Nat) : (decode m).card = (List.finRange 13).countP (fun i => m.testBit i.val) := by
  have hfull : (List.finRange 13).toFinset = (univ : Finset (Fin 13)) := by ext; simp
  simpa only [decode,hfull,Bool.decide_coe] using
    (List.nodup_finRange 13).card_eq_countP (P := fun i => m.testBit i.val = true)

private theorem testEncode (l : List (Fin 13)) (n : Nat) :
    (encodePoints l).testBit n = decide (∃ i ∈ l, i.val = n) := by
  induction l with
  | nil => simp [encodePoints]
  | cons v l ih =>
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,or_and_right,exists_or]

theorem decode_encode (B : Block) : decode (encodeBlock B) = B := by
  ext v
  simp only [decode,encodeBlock,mem_filter,mem_univ,true_and,testEncode,decide_eq_true_eq,
    blockPoints,List.mem_filter,List.mem_finRange,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hv⟩
    exact (Fin.ext hv) ▸ hi
  · exact fun h => ⟨v,h,rfl⟩

theorem canonical_of_codes (goodCode : ∀ k : Fin (2^13), Good (decode k.val)) (B : Block) (hB4 : B.card = 4) (h0 : 0 ∉ B)
    (hpetal : ∀ i, (B ∩ petal i).card ≤ 1) :
    ∃ (e : Fin 13 ≃ Fin 13) (j : Fin 3),
      e 0 = 0 ∧ star.image (Finset.image e) = star ∧ (base j).image e = B := by
  have hgood := goodCode ⟨encodeBlock B,E19TwelveLayoutKey.mask_bound B⟩
  have hgood' : Good (decode (encodeBlock B)) := hgood
  rw [decode_encode] at hgood'
  obtain ⟨hlen,hnd,hcenter,hstar,j,hbase⟩ := hgood' hB4 h0 hpetal
  have hinj : Function.Injective (relabel B) := by
    intro i j h
    have hi : i.val < (ordered B).length := hlen.symm ▸ i.isLt
    have hj : j.val < (ordered B).length := hlen.symm ▸ j.isLt
    rw [relabel,relabel,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext (hnd.getElem_inj_iff.mp h)
  let e := Equiv.ofBijective (relabel B) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e,j,hcenter,?_,hbase⟩
  have he : Function.Injective (Finset.image e : Block → Block) := by
    intro A C he
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,hwe⟩ := mem_image.mp (he ▸ mem_image_of_mem e h)
      exact (e.injective hwe) ▸ hw
    · intro h
      obtain ⟨w,hw,hwe⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem e h)
      exact (e.injective hwe) ▸ hw
  apply eq_of_subset_of_card_le
  · intro A hA
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact hstar i
  · rw [card_image_of_injective _ he]

end E19StarCanonBase
end
section
/- Choose a lexicographically minimal layout under the symmetries of a canonical star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarLayoutOrder

private def preserves (j : Fin 3) (e : Fin 13 ≃ Fin 13) : Prop :=
  e 0 = 0 ∧ E19StarCanonBase.star.image (Finset.image e) = E19StarCanonBase.star ∧
    (base j).image e = base j

theorem preserves_refl (j : Fin 3) : preserves j (Equiv.refl (Fin 13)) := by
  refine ⟨rfl,?_,?_⟩
  · change E19StarCanonBase.star.image (Finset.image id) = _
    have h : (Finset.image id : Block → Block) = id := by
      funext A
      exact Finset.image_id
    rw [h,Finset.image_id]
  · change (base j).image id = _
    simp

theorem preserves_trans (j : Fin 3) {e f : Fin 13 ≃ Fin 13}
    (he : preserves j e) (hf : preserves j f) : preserves j (e.trans f) := by
  obtain ⟨he0,heS,heb⟩ := he
  obtain ⟨hf0,hfS,hfb⟩ := hf
  have h : (Finset.image (e.trans f) : Block → Block) =
      Finset.image f ∘ Finset.image e := by
    funext A
    change A.image (fun x => f (e x)) = (A.image e).image f
    rw [image_image]
    rfl
  refine ⟨?_,?_,?_⟩
  · change f (e 0) = 0
    rw [he0,hf0]
  · rw [h,← image_image,heS,hfS]
  · rw [h,Function.comp_apply,heb,hfb]

theorem preserves_symm (j : Fin 3) {e : Fin 13 ≃ Fin 13}
    (he : preserves j e) : preserves j e.symm := by
  obtain ⟨h0,hS,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm h0.symm
      _ = 0 := e.symm_apply_apply 0
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hS]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

private def weight : List Nat → Nat
  | [] => 0
  | a :: xs => a * (8192 ^ xs.length) + weight xs

private def key (D : Finset Block) : Nat := weight ((D.image encodeBlock).sort (· ≤ ·))

theorem minimal (j : Fin 3) (D : Finset Block) :
    ∃ e : Fin 13 ≃ Fin 13, preserves j e ∧
      ∀ q, preserves j q → key (D.image (Finset.image e)) ≤
        key ((D.image (Finset.image e)).image (Finset.image q)) := by
  let Good (n : Nat) := ∃ r : Fin 13 ≃ Fin 13, preserves j r ∧
    key (D.image (Finset.image r)) = n
  have h : ∃ n, Good n :=
    ⟨_,Equiv.refl _,preserves_refl j,rfl⟩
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
  exact Nat.find_min' h ⟨e.trans q,preserves_trans j he hq,rfl⟩

end E19StarLayoutOrder
end
section
/- Validate the finite symmetries used to eliminate equivalent outside-star layouts. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder

namespace E19StarOutsidePermutations

private def codes : Fin 3 → List Nat
  | 0 => [0xbca9876543210, 0xcb9a876543210, 0xbc9a876543210, 0xcba9658743210, 0xbca9658743210, 0xcb9a658743210, 0xbc9a658743210, 0xcba9874365210, 0xbca9874365210, 0xcb9a874365210, 0xbc9a874365210, 0xcba9438765210, 0xbca9438765210, 0xcb9a438765210, 0xbc9a438765210, 0xcba9654387210, 0xbca9654387210, 0xcb9a654387210, 0xbc9a654387210, 0xcba9436587210, 0xbca9436587210, 0xcb9a436587210, 0xbc9a436587210, 0xcba9876521430, 0xbca9876521430, 0xcb9a876521430, 0xbc9a876521430, 0xcba9658721430, 0xbca9658721430, 0xcb9a658721430, 0xbc9a658721430, 0xcba9872165430, 0xbca9872165430, 0xcb9a872165430, 0xbc9a872165430, 0xcba9218765430, 0xbca9218765430, 0xcb9a218765430, 0xbc9a218765430, 0xcba9652187430, 0xbca9652187430, 0xcb9a652187430, 0xbc9a652187430, 0xcba9216587430, 0xbca9216587430, 0xcb9a216587430, 0xbc9a216587430, 0xcba9874321650, 0xbca9874321650, 0xcb9a874321650, 0xbc9a874321650, 0xcba9438721650, 0xbca9438721650, 0xcb9a438721650, 0xbc9a438721650, 0xcba9872143650, 0xbca9872143650, 0xcb9a872143650, 0xbc9a872143650, 0xcba9218743650, 0xbca9218743650, 0xcb9a218743650, 0xbc9a218743650, 0xcba9432187650, 0xbca9432187650, 0xcb9a432187650, 0xbc9a432187650, 0xcba9214387650, 0xbca9214387650, 0xcb9a214387650, 0xbc9a214387650, 0xcba9654321870, 0xbca9654321870, 0xcb9a654321870, 0xbc9a654321870, 0xcba9436521870, 0xbca9436521870, 0xcb9a436521870, 0xbc9a436521870, 0xcba9652143870, 0xbca9652143870, 0xcb9a652143870, 0xbc9a652143870, 0xcba9216543870, 0xbca9216543870, 0xcb9a216543870, 0xbc9a216543870, 0xcba9432165870, 0xbca9432165870, 0xcb9a432165870, 0xbc9a432165870, 0xcba9214365870, 0xbca9214365870, 0xcb9a214365870, 0xbc9a214365870]
  | 1 => [0xcba9786543210, 0xcb9a876543210, 0xcb9a786543210, 0xcb87a96543210, 0xcb879a6543210, 0xcb78a96543210, 0xcb789a6543210, 0xcba9874365210, 0xcba9784365210, 0xcb9a874365210, 0xcb9a784365210, 0xcb87a94365210, 0xcb879a4365210, 0xcb78a94365210, 0xcb789a4365210, 0xcba9876521430, 0xcba9786521430, 0xcb9a876521430, 0xcb9a786521430, 0xcb87a96521430, 0xcb879a6521430, 0xcb78a96521430, 0xcb789a6521430, 0xcba9872165430, 0xcba9782165430, 0xcb9a872165430, 0xcb9a782165430, 0xcb87a92165430, 0xcb879a2165430, 0xcb78a92165430, 0xcb789a2165430, 0xcba9874321650, 0xcba9784321650, 0xcb9a874321650, 0xcb9a784321650, 0xcb87a94321650, 0xcb879a4321650, 0xcb78a94321650, 0xcb789a4321650, 0xcba9872143650, 0xcba9782143650, 0xcb9a872143650, 0xcb9a782143650, 0xcb87a92143650, 0xcb879a2143650, 0xcb78a92143650, 0xcb789a2143650]
  | 2 => [0xbca9876543210, 0xcba9875643210, 0xbca9875643210, 0xcba9786543210, 0xbca9786543210, 0xcba9785643210, 0xbca9785643210, 0xcb9a876543210, 0xbc9a876543210, 0xcb9a875643210, 0xbc9a875643210, 0xcb9a786543210, 0xbc9a786543210, 0xcb9a785643210, 0xbc9a785643210, 0xcb87a96543210, 0xbc87a96543210, 0xcb87a95643210, 0xbc87a95643210, 0xcb879a6543210, 0xbc879a6543210, 0xcb879a5643210, 0xbc879a5643210, 0xcb78a96543210, 0xbc78a96543210, 0xcb78a95643210, 0xbc78a95643210, 0xcb789a6543210, 0xbc789a6543210, 0xcb789a5643210, 0xbc789a5643210, 0xcba9658743210, 0xbca9658743210, 0xcba9657843210, 0xbca9657843210, 0xcba9568743210, 0xbca9568743210, 0xcba9567843210, 0xbca9567843210, 0xcb9a658743210, 0xbc9a658743210, 0xcb9a657843210, 0xbc9a657843210, 0xcb9a568743210, 0xbc9a568743210, 0xcb9a567843210, 0xbc9a567843210, 0xcb65a98743210, 0xbc65a98743210, 0xcb65a97843210, 0xbc65a97843210, 0xcb659a8743210, 0xbc659a8743210, 0xcb659a7843210, 0xbc659a7843210, 0xcb56a98743210, 0xbc56a98743210, 0xcb56a97843210, 0xbc56a97843210, 0xcb569a8743210, 0xbc569a8743210, 0xcb569a7843210, 0xbc569a7843210, 0xcb8765a943210, 0xbc8765a943210, 0xcb87659a43210, 0xbc87659a43210, 0xcb8756a943210, 0xbc8756a943210, 0xcb87569a43210, 0xbc87569a43210, 0xcb7865a943210, 0xbc7865a943210, 0xcb78659a43210, 0xbc78659a43210, 0xcb7856a943210, 0xbc7856a943210, 0xcb78569a43210, 0xbc78569a43210, 0xcb6587a943210, 0xbc6587a943210, 0xcb65879a43210, 0xbc65879a43210, 0xcb6578a943210, 0xbc6578a943210, 0xcb65789a43210, 0xbc65789a43210, 0xcb5687a943210, 0xbc5687a943210, 0xcb56879a43210, 0xbc56879a43210, 0xcb5678a943210, 0xbc5678a943210, 0xcb56789a43210, 0xbc56789a43210, 0xcba9876521430, 0xbca9876521430, 0xcba9875621430, 0xbca9875621430, 0xcba9786521430, 0xbca9786521430, 0xcba9785621430, 0xbca9785621430, 0xcb9a876521430, 0xbc9a876521430, 0xcb9a875621430, 0xbc9a875621430, 0xcb9a786521430, 0xbc9a786521430, 0xcb9a785621430, 0xbc9a785621430, 0xcb87a96521430, 0xbc87a96521430, 0xcb87a95621430, 0xbc87a95621430, 0xcb879a6521430, 0xbc879a6521430, 0xcb879a5621430, 0xbc879a5621430, 0xcb78a96521430, 0xbc78a96521430, 0xcb78a95621430, 0xbc78a95621430, 0xcb789a6521430, 0xbc789a6521430, 0xcb789a5621430, 0xbc789a5621430, 0xcba9658721430, 0xbca9658721430, 0xcba9657821430, 0xbca9657821430, 0xcba9568721430, 0xbca9568721430, 0xcba9567821430, 0xbca9567821430, 0xcb9a658721430, 0xbc9a658721430, 0xcb9a657821430, 0xbc9a657821430, 0xcb9a568721430, 0xbc9a568721430, 0xcb9a567821430, 0xbc9a567821430, 0xcb65a98721430, 0xbc65a98721430, 0xcb65a97821430, 0xbc65a97821430, 0xcb659a8721430, 0xbc659a8721430, 0xcb659a7821430, 0xbc659a7821430, 0xcb56a98721430, 0xbc56a98721430, 0xcb56a97821430, 0xbc56a97821430, 0xcb569a8721430, 0xbc569a8721430, 0xcb569a7821430, 0xbc569a7821430, 0xcb8765a921430, 0xbc8765a921430, 0xcb87659a21430, 0xbc87659a21430, 0xcb8756a921430, 0xbc8756a921430, 0xcb87569a21430, 0xbc87569a21430, 0xcb7865a921430, 0xbc7865a921430, 0xcb78659a21430, 0xbc78659a21430, 0xcb7856a921430, 0xbc7856a921430, 0xcb78569a21430, 0xbc78569a21430, 0xcb6587a921430, 0xbc6587a921430, 0xcb65879a21430, 0xbc65879a21430, 0xcb6578a921430, 0xbc6578a921430, 0xcb65789a21430, 0xbc65789a21430, 0xcb5687a921430, 0xbc5687a921430, 0xcb56879a21430, 0xbc56879a21430, 0xcb5678a921430, 0xbc5678a921430, 0xcb56789a21430, 0xbc56789a21430]

private def label (code : Nat) (i : Fin 13) : Fin 13 :=
  Fin.ofNat (n := 13) ((code >>> (4*i.val)) % 16)

private def Check (j : Fin 3) (code : Nat) : Prop :=
  let f := label code
  let xs := List.ofFn f
  xs.Nodup ∧ f 0 = 0 ∧ E19StarCanonBase.star.image (Finset.image f) = E19StarCanonBase.star ∧
    (base j).image f = base j

private instance (j : Fin 3) (code : Nat) : Decidable (Check j code) := by
  unfold Check
  infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5500000 in
theorem checked (j : Fin 3) :
    (codes j).all (fun code => decide (Check j code)) = true := by
  fin_cases j <;> decide +kernel

theorem equivalence (j : Fin 3) (code : Nat) (h : code ∈ codes j) :
    ∃ e : Fin 13 ≃ Fin 13, (e : Fin 13 → Fin 13) = label code ∧ preserves j e := by
  have hh := of_decide_eq_true (List.all_eq_true.mp (checked j) code h)
  obtain ⟨hnd,h0,hS,hB⟩ := hh
  have hinj := List.nodup_ofFn.mp hnd
  let e := Equiv.ofBijective (label code) (Finite.injective_iff_bijective.mp hinj)
  exact ⟨e,rfl,h0,hS,hB⟩

private def canonical (j : Fin 3) (D : Finset Block) : Prop :=
  ∀ code ∈ codes j, key D ≤ key (D.image (Finset.image (label code)))

theorem canonical_of_minimal (j : Fin 3) (D : Finset Block)
    (h : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    canonical j D := by
  intro code hcode
  obtain ⟨q,hq,hqS⟩ := equivalence j code hcode
  simpa only [hq] using h q hqS

end E19StarOutsidePermutations
end
section
/- Compare the packed keys of initial parts of sorted layouts. -/

open E19StarLayoutOrder

namespace E19StarWeightOrder

theorem weight_append (xs ys : List Nat) :
    weight (xs ++ ys) = weight xs * 8192^ys.length + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [List.cons_append,weight,List.length_append,ih,Nat.pow_add,Nat.add_mul,
      Nat.mul_assoc,Nat.add_assoc]

theorem weight_bound (xs : List Nat) (h : ∀ x ∈ xs, x < 8192) : weight xs < 8192^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [weight,List.length_cons,Nat.pow_succ]
    calc
      x * 8192^xs.length + weight xs < x * 8192^xs.length + 8192^xs.length :=
        Nat.add_lt_add_left htail _
      _ = (x+1) * 8192^xs.length := by simp [Nat.add_mul]
      _ ≤ 8192 ^ xs.length * 8192 := by
        rw [Nat.mul_comm _ 8192]
        exact Nat.mul_le_mul_right _ hx

theorem weight_mono {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys) :
    weight xs ≤ weight ys := by
  induction h with
  | nil => exact le_rfl
  | @cons a b xs ys hab ht ih =>
    simp only [weight,List.Forall₂.length_eq ht]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) ih

private theorem front_take (a : Nat) (xs : List Nat) (k : Nat)
    (hk : k ≤ xs.length) (ha : ∀ x ∈ xs, a ≤ x) (hs : xs.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) ((a :: xs).take k) (xs.take k) := by
  induction xs generalizing a k with
  | nil =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [h0]
  | cons b xs ih =>
    cases k with
    | zero => exact List.Forall₂.nil
    | succ k =>
      obtain ⟨hb,hs'⟩ := List.pairwise_cons.mp hs
      exact List.Forall₂.cons (ha b (by simp)) (ih b k (Nat.le_of_succ_le_succ hk) hb hs')

private theorem forall₂_le_trans {xs ys zs : List Nat}
    (hxy : List.Forall₂ (· ≤ ·) xs ys) (hyz : List.Forall₂ (· ≤ ·) ys zs) :
    List.Forall₂ (· ≤ ·) xs zs := by
  apply List.forall₂_of_length_eq_of_get (hxy.length_eq.trans hyz.length_eq)
  intro i hx hz
  have hy : i < ys.length := hxy.length_eq ▸ hx
  exact le_trans (hxy.get hx hy) (hyz.get hy hz)

theorem take_of_sublist (xs ys : List Nat) (hsub : xs.Sublist ys) (hs : ys.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) (ys.take xs.length) xs := by
  induction hsub with
  | slnil => simp
  | @cons xs ys a h ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    exact forall₂_le_trans (front_take a ys xs.length h.length_le ha ht) (ih ht)
  | @cons_cons xs ys a h ih =>
    exact List.Forall₂.cons le_rfl (ih (List.pairwise_cons.mp hs).2)

theorem minimum_prefix (xs ys : List Nat) (k : Nat)
    (hlen : xs.length = ys.length) (hc : ∀ b ∈ ys, b < 8192)
    (hmin : weight xs ≤ weight ys) : weight (xs.take k) ≤ weight (ys.take k) := by
  by_contra hn
  have hgt : weight (ys.take k) + 1 ≤ weight (xs.take k) := Nat.lt_of_not_ge hn
  have hd : (xs.drop k).length = (ys.drop k).length := by simp [hlen]
  have hb' := weight_bound (ys.drop k) (fun b hb' => hc b (List.mem_of_mem_drop hb'))
  have hx := weight_append (xs.take k) (xs.drop k)
  have hy := weight_append (ys.take k) (ys.drop k)
  rw [List.take_append_drop,hd] at hx
  rw [List.take_append_drop] at hy
  have hprod := Nat.mul_le_mul_right (8192^(ys.drop k).length) hgt
  rw [Nat.add_mul,Nat.one_mul] at hprod
  omega

end E19StarWeightOrder
end
section
/- A minimal layout has minimal sorted prefixes under each star symmetry. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder E19StarWeightOrder
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarOutsidePrefixOrder

private def masks (D : Finset Block) : List Nat := (D.image encodeBlock).sort (· ≤ ·)

private theorem encode_injective : Function.Injective encodeBlock :=
  fun A B h => (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))

private theorem mask_length (D : Finset Block) : (masks D).length = D.card := by
  simp [masks,card_image_of_injective _ encode_injective]

private theorem mask_bound (D : Finset Block) (x : Nat) (hx : x ∈ masks D) : x < 8192 := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hx)
  exact E19TwelveLayoutKey.mask_bound A

private theorem mask_sublist {D E : Finset Block} (hDE : D ⊆ E) :
    (masks D).Sublist (masks E) := by
  apply List.sublist_of_subperm_of_sortedLE
  · apply List.subperm_of_subset (sort_nodup _ (· ≤ ·))
    intro x hx
    exact (mem_sort (· ≤ ·)).mpr
      (image_subset_image hDE ((mem_sort (· ≤ ·)).mp hx))
  · exact (pairwise_sort _ _).sortedLE
  · exact (pairwise_sort _ _).sortedLE

private def prefixOK (j : Fin 3) (xs : List Nat) : Bool :=
  let D := (xs.map decode).toFinset
  (E19StarOutsidePermutations.codes j).all fun c =>
    Nat.ble (weight xs) (key (D.image (Finset.image (E19StarOutsidePermutations.label c))))

theorem prefix_le (D : Finset Block) (k : Nat) (e : Fin 13 ≃ Fin 13)
    (hk : k ≤ (masks D).length) (hmin : key D ≤ key (D.image (Finset.image e))) :
    weight ((masks D).take k) ≤
      key (((((masks D).take k).map decode).toFinset).image (Finset.image e)) := by
  let xs := (masks D).take k
  let P := (xs.map decode).toFinset
  have hPD : P ⊆ D := by
    intro A hA
    obtain ⟨m,hm,hAm⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
    rw [decode_encode] at hAm
    exact hAm ▸ hB
  have hPkey : P.image encodeBlock = xs.toFinset := by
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
    · exact (sort_nodup _ _).sublist (List.take_sublist k (masks D))
  let E := D.image (Finset.image e)
  let PE := P.image (Finset.image e)
  have hmap : Function.Injective (Finset.image e : Block → Block) :=
    image_injective e.injective
  have hlenE : (masks D).length = (masks E).length := by
    simp only [mask_length,E,card_image_of_injective _ hmap]
  have hlenPE : (masks PE).length = k := by
    rw [mask_length,show PE.card = P.card from card_image_of_injective _ hmap,hcardP]
  have hsub : (masks PE).Sublist (masks E) := mask_sublist (image_subset_image hPD)
  have hordered := take_of_sublist _ _ hsub (pairwise_sort _ _)
  rw [hlenPE] at hordered
  have hprefix : weight xs ≤ weight ((masks E).take k) :=
    minimum_prefix (masks D) (masks E) k hlenE (mask_bound E) hmin
  exact hprefix.trans (weight_mono hordered)

theorem prefixOK_of_minimal (j : Fin 3) (D : Finset Block) (k : Nat)
    (hk : k ≤ (masks D).length)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    prefixOK j ((masks D).take k) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨e,he,hpres⟩ := E19StarOutsidePermutations.equivalence j c hc
  rw [← he,Nat.ble_eq]
  exact prefix_le D k e hk (hmin e hpres)

end E19StarOutsidePrefixOrder
end
section
/- Evaluate prefix symmetry tests without decoding intermediate finite sets. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarOutsidePermutations
open E19StarLayoutOrder E19StarOutsidePrefixOrder
open E19H3Case5BitPartition (encodeBlock encodePoints blockPoints)

namespace E19StarOutsideMaskMap

private def mapMask (code mask : Nat) : Nat :=
  encodePoints (((List.finRange 13).filter fun i => mask.testBit i.val).map (label code))

private theorem encode_bit (xs : List (Fin 13)) (n : Nat) :
    (encodePoints xs).testBit n = decide (∃ i ∈ xs, i.val = n) := by
  induction xs with
  | nil => simp [encodePoints]
  | cons i xs ih =>
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,or_and_right,exists_or]

theorem mapMask_eq (code mask : Nat) :
    mapMask code mask = encodeBlock ((decode mask).image (label code)) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [mapMask,encodeBlock,encode_bit,encode_bit]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,hx,hxn⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' : y ∈ decode mask := by simpa [decode] using (List.mem_filter.mp hy).2
    have hmem := mem_image_of_mem (label code) hy'
    exact ⟨label code y,by simpa [blockPoints] using hmem,hxn⟩
  · rintro ⟨x,hx,hxn⟩
    have hx' : x ∈ (decode mask).image (label code) := by simpa [blockPoints] using hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact ⟨label code y,List.mem_map.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_finRange _,by simpa [decode] using hy⟩,rfl⟩,hxn⟩

theorem image_eq (code : Nat) (xs : List Nat) :
    (((xs.map decode).toFinset.image (Finset.image (label code))).image encodeBlock) =
      (xs.map (mapMask code)).toFinset := by
  ext x
  simp only [mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,hx⟩
    exact ⟨m,hm,(mapMask_eq _ _).trans hx⟩
  · rintro ⟨m,hm,rfl⟩
    rw [mapMask_eq]
    exact ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,rfl⟩

private def fastPrefixOK (j : Fin 3) (xs : List Nat) : Bool :=
  (codes j).all fun c => Nat.ble (weight xs) (weight ((xs.map (mapMask c)).toFinset.sort (· ≤ ·)))

theorem fastPrefixOK_eq (j : Fin 3) (xs : List Nat) : fastPrefixOK j xs = prefixOK j xs := by
  unfold fastPrefixOK prefixOK key
  congr 1
  funext c
  rw [image_eq]

end E19StarOutsideMaskMap
end
section
/- Validate the coordinate symmetries of a normalized inside star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarLayoutOrder

namespace E19StarInsidePermutations

open E19StarOutsidePermutations (label)

private def Check (code : Nat) : Prop :=
  let f := label code
  (List.ofFn f).Nodup ∧ f 0 = 0 ∧
    petals.image (Finset.image f) = petals ∧ base.image f = base

private instance (code : Nat) : Decidable (Check code) := by
  unfold Check
  infer_instance

private def part0 : List Nat := [0xcba9876534210, 0xcba9875643210, 0xcba9875634210, 0xcba9786543210, 0xcba9786534210, 0xcba9785643210, 0xcba9785634210, 0xcb9a876543210, 0xcb9a876534210, 0xcb9a875643210, 0xcb9a875634210, 0xcb9a786543210, 0xcb9a786534210, 0xcb9a785643210, 0xcb9a785634210, 0xcb87a96543210, 0xcb87a96534210, 0xcb87a95643210, 0xcb87a95634210, 0xcb879a6543210, 0xcb879a6534210, 0xcb879a5643210, 0xcb879a5634210, 0xcb78a96543210, 0xcb78a96534210, 0xcb78a95643210, 0xcb78a95634210, 0xcb789a6543210, 0xcb789a6534210, 0xcb789a5643210, 0xcb789a5634210, 0xcba9658743210, 0xcba9658734210, 0xcba9657843210, 0xcba9657834210, 0xcba9568743210, 0xcba9568734210, 0xcba9567843210, 0xcba9567834210, 0xcb9a658743210, 0xcb9a658734210, 0xcb9a657843210, 0xcb9a657834210, 0xcb9a568743210, 0xcb9a568734210, 0xcb9a567843210, 0xcb9a567834210, 0xcb65a98743210, 0xcb65a98734210, 0xcb65a97843210, 0xcb65a97834210, 0xcb659a8743210, 0xcb659a8734210, 0xcb659a7843210, 0xcb659a7834210, 0xcb56a98743210, 0xcb56a98734210, 0xcb56a97843210, 0xcb56a97834210, 0xcb569a8743210, 0xcb569a8734210, 0xcb569a7843210, 0xcb569a7834210, 0xcb8765a943210, 0xcb8765a934210, 0xcb87659a43210, 0xcb87659a34210, 0xcb8756a943210, 0xcb8756a934210, 0xcb87569a43210, 0xcb87569a34210, 0xcb7865a943210, 0xcb7865a934210, 0xcb78659a43210, 0xcb78659a34210, 0xcb7856a943210, 0xcb7856a934210, 0xcb78569a43210, 0xcb78569a34210, 0xcb6587a943210, 0xcb6587a934210, 0xcb65879a43210, 0xcb65879a34210, 0xcb6578a943210, 0xcb6578a934210, 0xcb65789a43210, 0xcb65789a34210, 0xcb5687a943210, 0xcb5687a934210, 0xcb56879a43210, 0xcb56879a34210, 0xcb5678a943210, 0xcb5678a934210, 0xcb56789a43210, 0xcb56789a34210, 0xcba9874365210, 0xcba9874356210, 0xcba9873465210, 0xcba9873456210, 0xcba9784365210, 0xcba9784356210, 0xcba9783465210, 0xcba9783456210, 0xcb9a874365210, 0xcb9a874356210, 0xcb9a873465210, 0xcb9a873456210, 0xcb9a784365210, 0xcb9a784356210, 0xcb9a783465210, 0xcb9a783456210, 0xcb87a94365210, 0xcb87a94356210, 0xcb87a93465210, 0xcb87a93456210, 0xcb879a4365210, 0xcb879a4356210, 0xcb879a3465210, 0xcb879a3456210, 0xcb78a94365210, 0xcb78a94356210, 0xcb78a93465210, 0xcb78a93456210, 0xcb789a4365210, 0xcb789a4356210, 0xcb789a3465210, 0xcb789a3456210, 0xcba9438765210, 0xcba9438756210, 0xcba9437865210, 0xcba9437856210, 0xcba9348765210, 0xcba9348756210, 0xcba9347865210, 0xcba9347856210, 0xcb9a438765210, 0xcb9a438756210, 0xcb9a437865210, 0xcb9a437856210, 0xcb9a348765210, 0xcb9a348756210, 0xcb9a347865210, 0xcb9a347856210, 0xcb43a98765210]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part0_checked : part0.all (fun c => decide (Check c)) = true := by decide +kernel

private def part1 : List Nat := [0xcb43a98756210, 0xcb43a97865210, 0xcb43a97856210, 0xcb439a8765210, 0xcb439a8756210, 0xcb439a7865210, 0xcb439a7856210, 0xcb34a98765210, 0xcb34a98756210, 0xcb34a97865210, 0xcb34a97856210, 0xcb349a8765210, 0xcb349a8756210, 0xcb349a7865210, 0xcb349a7856210, 0xcb8743a965210, 0xcb8743a956210, 0xcb87439a65210, 0xcb87439a56210, 0xcb8734a965210, 0xcb8734a956210, 0xcb87349a65210, 0xcb87349a56210, 0xcb7843a965210, 0xcb7843a956210, 0xcb78439a65210, 0xcb78439a56210, 0xcb7834a965210, 0xcb7834a956210, 0xcb78349a65210, 0xcb78349a56210, 0xcb4387a965210, 0xcb4387a956210, 0xcb43879a65210, 0xcb43879a56210, 0xcb4378a965210, 0xcb4378a956210, 0xcb43789a65210, 0xcb43789a56210, 0xcb3487a965210, 0xcb3487a956210, 0xcb34879a65210, 0xcb34879a56210, 0xcb3478a965210, 0xcb3478a956210, 0xcb34789a65210, 0xcb34789a56210, 0xcba9654387210, 0xcba9654378210, 0xcba9653487210, 0xcba9653478210, 0xcba9564387210, 0xcba9564378210, 0xcba9563487210, 0xcba9563478210, 0xcb9a654387210, 0xcb9a654378210, 0xcb9a653487210, 0xcb9a653478210, 0xcb9a564387210, 0xcb9a564378210, 0xcb9a563487210, 0xcb9a563478210, 0xcb65a94387210, 0xcb65a94378210, 0xcb65a93487210, 0xcb65a93478210, 0xcb659a4387210, 0xcb659a4378210, 0xcb659a3487210, 0xcb659a3478210, 0xcb56a94387210, 0xcb56a94378210, 0xcb56a93487210, 0xcb56a93478210, 0xcb569a4387210, 0xcb569a4378210, 0xcb569a3487210, 0xcb569a3478210, 0xcba9436587210, 0xcba9436578210, 0xcba9435687210, 0xcba9435678210, 0xcba9346587210, 0xcba9346578210, 0xcba9345687210, 0xcba9345678210, 0xcb9a436587210, 0xcb9a436578210, 0xcb9a435687210, 0xcb9a435678210, 0xcb9a346587210, 0xcb9a346578210, 0xcb9a345687210, 0xcb9a345678210, 0xcb43a96587210, 0xcb43a96578210, 0xcb43a95687210, 0xcb43a95678210, 0xcb439a6587210, 0xcb439a6578210, 0xcb439a5687210, 0xcb439a5678210, 0xcb34a96587210, 0xcb34a96578210, 0xcb34a95687210, 0xcb34a95678210, 0xcb349a6587210, 0xcb349a6578210, 0xcb349a5687210, 0xcb349a5678210, 0xcb6543a987210, 0xcb6543a978210, 0xcb65439a87210, 0xcb65439a78210, 0xcb6534a987210, 0xcb6534a978210, 0xcb65349a87210, 0xcb65349a78210, 0xcb5643a987210, 0xcb5643a978210, 0xcb56439a87210, 0xcb56439a78210, 0xcb5634a987210, 0xcb5634a978210, 0xcb56349a87210, 0xcb56349a78210, 0xcb4365a987210, 0xcb4365a978210, 0xcb43659a87210, 0xcb43659a78210, 0xcb4356a987210, 0xcb4356a978210, 0xcb43569a87210, 0xcb43569a78210, 0xcb3465a987210, 0xcb3465a978210, 0xcb34659a87210, 0xcb34659a78210, 0xcb3456a987210, 0xcb3456a978210, 0xcb34569a87210, 0xcb34569a78210, 0xcb876543a9210]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part1_checked : part1.all (fun c => decide (Check c)) = true := by decide +kernel

private def part2 : List Nat := [0xcb8765439a210, 0xcb876534a9210, 0xcb8765349a210, 0xcb875643a9210, 0xcb8756439a210, 0xcb875634a9210, 0xcb8756349a210, 0xcb786543a9210, 0xcb7865439a210, 0xcb786534a9210, 0xcb7865349a210, 0xcb785643a9210, 0xcb7856439a210, 0xcb785634a9210, 0xcb7856349a210, 0xcb658743a9210, 0xcb6587439a210, 0xcb658734a9210, 0xcb6587349a210, 0xcb657843a9210, 0xcb6578439a210, 0xcb657834a9210, 0xcb6578349a210, 0xcb568743a9210, 0xcb5687439a210, 0xcb568734a9210, 0xcb5687349a210, 0xcb567843a9210, 0xcb5678439a210, 0xcb567834a9210, 0xcb5678349a210, 0xcb874365a9210, 0xcb8743659a210, 0xcb874356a9210, 0xcb8743569a210, 0xcb873465a9210, 0xcb8734659a210, 0xcb873456a9210, 0xcb8734569a210, 0xcb784365a9210, 0xcb7843659a210, 0xcb784356a9210, 0xcb7843569a210, 0xcb783465a9210, 0xcb7834659a210, 0xcb783456a9210, 0xcb7834569a210, 0xcb438765a9210, 0xcb4387659a210, 0xcb438756a9210, 0xcb4387569a210, 0xcb437865a9210, 0xcb4378659a210, 0xcb437856a9210, 0xcb4378569a210, 0xcb348765a9210, 0xcb3487659a210, 0xcb348756a9210, 0xcb3487569a210, 0xcb347865a9210, 0xcb3478659a210, 0xcb347856a9210, 0xcb3478569a210, 0xcb654387a9210, 0xcb6543879a210, 0xcb654378a9210, 0xcb6543789a210, 0xcb653487a9210, 0xcb6534879a210, 0xcb653478a9210, 0xcb6534789a210, 0xcb564387a9210, 0xcb5643879a210, 0xcb564378a9210, 0xcb5643789a210, 0xcb563487a9210, 0xcb5634879a210, 0xcb563478a9210, 0xcb5634789a210, 0xcb436587a9210, 0xcb4365879a210, 0xcb436578a9210, 0xcb4365789a210, 0xcb435687a9210, 0xcb4356879a210, 0xcb435678a9210, 0xcb4356789a210, 0xcb346587a9210, 0xcb3465879a210, 0xcb346578a9210, 0xcb3465789a210, 0xcb345687a9210, 0xcb3456879a210, 0xcb345678a9210, 0xcb3456789a210, 0xc2a9876543b10, 0xc2a9876534b10, 0xc2a9875643b10, 0xc2a9875634b10, 0xc2a9786543b10, 0xc2a9786534b10, 0xc2a9785643b10, 0xc2a9785634b10, 0xc29a876543b10, 0xc29a876534b10, 0xc29a875643b10, 0xc29a875634b10, 0xc29a786543b10, 0xc29a786534b10, 0xc29a785643b10, 0xc29a785634b10, 0xc287a96543b10, 0xc287a96534b10, 0xc287a95643b10, 0xc287a95634b10, 0xc2879a6543b10, 0xc2879a6534b10, 0xc2879a5643b10, 0xc2879a5634b10, 0xc278a96543b10, 0xc278a96534b10, 0xc278a95643b10, 0xc278a95634b10, 0xc2789a6543b10, 0xc2789a6534b10, 0xc2789a5643b10, 0xc2789a5634b10, 0xc2a9658743b10, 0xc2a9658734b10, 0xc2a9657843b10, 0xc2a9657834b10, 0xc2a9568743b10, 0xc2a9568734b10, 0xc2a9567843b10, 0xc2a9567834b10, 0xc29a658743b10, 0xc29a658734b10, 0xc29a657843b10, 0xc29a657834b10, 0xc29a568743b10, 0xc29a568734b10, 0xc29a567843b10, 0xc29a567834b10, 0xc265a98743b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part2_checked : part2.all (fun c => decide (Check c)) = true := by decide +kernel

private def part3 : List Nat := [0xc265a98734b10, 0xc265a97843b10, 0xc265a97834b10, 0xc2659a8743b10, 0xc2659a8734b10, 0xc2659a7843b10, 0xc2659a7834b10, 0xc256a98743b10, 0xc256a98734b10, 0xc256a97843b10, 0xc256a97834b10, 0xc2569a8743b10, 0xc2569a8734b10, 0xc2569a7843b10, 0xc2569a7834b10, 0xc28765a943b10, 0xc28765a934b10, 0xc287659a43b10, 0xc287659a34b10, 0xc28756a943b10, 0xc28756a934b10, 0xc287569a43b10, 0xc287569a34b10, 0xc27865a943b10, 0xc27865a934b10, 0xc278659a43b10, 0xc278659a34b10, 0xc27856a943b10, 0xc27856a934b10, 0xc278569a43b10, 0xc278569a34b10, 0xc26587a943b10, 0xc26587a934b10, 0xc265879a43b10, 0xc265879a34b10, 0xc26578a943b10, 0xc26578a934b10, 0xc265789a43b10, 0xc265789a34b10, 0xc25687a943b10, 0xc25687a934b10, 0xc256879a43b10, 0xc256879a34b10, 0xc25678a943b10, 0xc25678a934b10, 0xc256789a43b10, 0xc256789a34b10, 0xc2a9874365b10, 0xc2a9874356b10, 0xc2a9873465b10, 0xc2a9873456b10, 0xc2a9784365b10, 0xc2a9784356b10, 0xc2a9783465b10, 0xc2a9783456b10, 0xc29a874365b10, 0xc29a874356b10, 0xc29a873465b10, 0xc29a873456b10, 0xc29a784365b10, 0xc29a784356b10, 0xc29a783465b10, 0xc29a783456b10, 0xc287a94365b10, 0xc287a94356b10, 0xc287a93465b10, 0xc287a93456b10, 0xc2879a4365b10, 0xc2879a4356b10, 0xc2879a3465b10, 0xc2879a3456b10, 0xc278a94365b10, 0xc278a94356b10, 0xc278a93465b10, 0xc278a93456b10, 0xc2789a4365b10, 0xc2789a4356b10, 0xc2789a3465b10, 0xc2789a3456b10, 0xc2a9438765b10, 0xc2a9438756b10, 0xc2a9437865b10, 0xc2a9437856b10, 0xc2a9348765b10, 0xc2a9348756b10, 0xc2a9347865b10, 0xc2a9347856b10, 0xc29a438765b10, 0xc29a438756b10, 0xc29a437865b10, 0xc29a437856b10, 0xc29a348765b10, 0xc29a348756b10, 0xc29a347865b10, 0xc29a347856b10, 0xc243a98765b10, 0xc243a98756b10, 0xc243a97865b10, 0xc243a97856b10, 0xc2439a8765b10, 0xc2439a8756b10, 0xc2439a7865b10, 0xc2439a7856b10, 0xc234a98765b10, 0xc234a98756b10, 0xc234a97865b10, 0xc234a97856b10, 0xc2349a8765b10, 0xc2349a8756b10, 0xc2349a7865b10, 0xc2349a7856b10, 0xc28743a965b10, 0xc28743a956b10, 0xc287439a65b10, 0xc287439a56b10, 0xc28734a965b10, 0xc28734a956b10, 0xc287349a65b10, 0xc287349a56b10, 0xc27843a965b10, 0xc27843a956b10, 0xc278439a65b10, 0xc278439a56b10, 0xc27834a965b10, 0xc27834a956b10, 0xc278349a65b10, 0xc278349a56b10, 0xc24387a965b10, 0xc24387a956b10, 0xc243879a65b10, 0xc243879a56b10, 0xc24378a965b10, 0xc24378a956b10, 0xc243789a65b10, 0xc243789a56b10, 0xc23487a965b10, 0xc23487a956b10, 0xc234879a65b10, 0xc234879a56b10, 0xc23478a965b10, 0xc23478a956b10, 0xc234789a65b10, 0xc234789a56b10, 0xc2a9654387b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part3_checked : part3.all (fun c => decide (Check c)) = true := by decide +kernel

private def part4 : List Nat := [0xc2a9654378b10, 0xc2a9653487b10, 0xc2a9653478b10, 0xc2a9564387b10, 0xc2a9564378b10, 0xc2a9563487b10, 0xc2a9563478b10, 0xc29a654387b10, 0xc29a654378b10, 0xc29a653487b10, 0xc29a653478b10, 0xc29a564387b10, 0xc29a564378b10, 0xc29a563487b10, 0xc29a563478b10, 0xc265a94387b10, 0xc265a94378b10, 0xc265a93487b10, 0xc265a93478b10, 0xc2659a4387b10, 0xc2659a4378b10, 0xc2659a3487b10, 0xc2659a3478b10, 0xc256a94387b10, 0xc256a94378b10, 0xc256a93487b10, 0xc256a93478b10, 0xc2569a4387b10, 0xc2569a4378b10, 0xc2569a3487b10, 0xc2569a3478b10, 0xc2a9436587b10, 0xc2a9436578b10, 0xc2a9435687b10, 0xc2a9435678b10, 0xc2a9346587b10, 0xc2a9346578b10, 0xc2a9345687b10, 0xc2a9345678b10, 0xc29a436587b10, 0xc29a436578b10, 0xc29a435687b10, 0xc29a435678b10, 0xc29a346587b10, 0xc29a346578b10, 0xc29a345687b10, 0xc29a345678b10, 0xc243a96587b10, 0xc243a96578b10, 0xc243a95687b10, 0xc243a95678b10, 0xc2439a6587b10, 0xc2439a6578b10, 0xc2439a5687b10, 0xc2439a5678b10, 0xc234a96587b10, 0xc234a96578b10, 0xc234a95687b10, 0xc234a95678b10, 0xc2349a6587b10, 0xc2349a6578b10, 0xc2349a5687b10, 0xc2349a5678b10, 0xc26543a987b10, 0xc26543a978b10, 0xc265439a87b10, 0xc265439a78b10, 0xc26534a987b10, 0xc26534a978b10, 0xc265349a87b10, 0xc265349a78b10, 0xc25643a987b10, 0xc25643a978b10, 0xc256439a87b10, 0xc256439a78b10, 0xc25634a987b10, 0xc25634a978b10, 0xc256349a87b10, 0xc256349a78b10, 0xc24365a987b10, 0xc24365a978b10, 0xc243659a87b10, 0xc243659a78b10, 0xc24356a987b10, 0xc24356a978b10, 0xc243569a87b10, 0xc243569a78b10, 0xc23465a987b10, 0xc23465a978b10, 0xc234659a87b10, 0xc234659a78b10, 0xc23456a987b10, 0xc23456a978b10, 0xc234569a87b10, 0xc234569a78b10, 0xc2876543a9b10, 0xc28765439ab10, 0xc2876534a9b10, 0xc28765349ab10, 0xc2875643a9b10, 0xc28756439ab10, 0xc2875634a9b10, 0xc28756349ab10, 0xc2786543a9b10, 0xc27865439ab10, 0xc2786534a9b10, 0xc27865349ab10, 0xc2785643a9b10, 0xc27856439ab10, 0xc2785634a9b10, 0xc27856349ab10, 0xc2658743a9b10, 0xc26587439ab10, 0xc2658734a9b10, 0xc26587349ab10, 0xc2657843a9b10, 0xc26578439ab10, 0xc2657834a9b10, 0xc26578349ab10, 0xc2568743a9b10, 0xc25687439ab10, 0xc2568734a9b10, 0xc25687349ab10, 0xc2567843a9b10, 0xc25678439ab10, 0xc2567834a9b10, 0xc25678349ab10, 0xc2874365a9b10, 0xc28743659ab10, 0xc2874356a9b10, 0xc28743569ab10, 0xc2873465a9b10, 0xc28734659ab10, 0xc2873456a9b10, 0xc28734569ab10, 0xc2784365a9b10, 0xc27843659ab10, 0xc2784356a9b10, 0xc27843569ab10, 0xc2783465a9b10, 0xc27834659ab10, 0xc2783456a9b10, 0xc27834569ab10, 0xc2438765a9b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part4_checked : part4.all (fun c => decide (Check c)) = true := by decide +kernel

private def part5 : List Nat := [0xc24387659ab10, 0xc2438756a9b10, 0xc24387569ab10, 0xc2437865a9b10, 0xc24378659ab10, 0xc2437856a9b10, 0xc24378569ab10, 0xc2348765a9b10, 0xc23487659ab10, 0xc2348756a9b10, 0xc23487569ab10, 0xc2347865a9b10, 0xc23478659ab10, 0xc2347856a9b10, 0xc23478569ab10, 0xc2654387a9b10, 0xc26543879ab10, 0xc2654378a9b10, 0xc26543789ab10, 0xc2653487a9b10, 0xc26534879ab10, 0xc2653478a9b10, 0xc26534789ab10, 0xc2564387a9b10, 0xc25643879ab10, 0xc2564378a9b10, 0xc25643789ab10, 0xc2563487a9b10, 0xc25634879ab10, 0xc2563478a9b10, 0xc25634789ab10, 0xc2436587a9b10, 0xc24365879ab10, 0xc2436578a9b10, 0xc24365789ab10, 0xc2435687a9b10, 0xc24356879ab10, 0xc2435678a9b10, 0xc24356789ab10, 0xc2346587a9b10, 0xc23465879ab10, 0xc2346578a9b10, 0xc23465789ab10, 0xc2345687a9b10, 0xc23456879ab10, 0xc2345678a9b10, 0xc23456789ab10, 0xcba9876543120, 0xcba9876534120, 0xcba9875643120, 0xcba9875634120, 0xcba9786543120, 0xcba9786534120, 0xcba9785643120, 0xcba9785634120, 0xcb9a876543120, 0xcb9a876534120, 0xcb9a875643120, 0xcb9a875634120, 0xcb9a786543120, 0xcb9a786534120, 0xcb9a785643120, 0xcb9a785634120, 0xcb87a96543120, 0xcb87a96534120, 0xcb87a95643120, 0xcb87a95634120, 0xcb879a6543120, 0xcb879a6534120, 0xcb879a5643120, 0xcb879a5634120, 0xcb78a96543120, 0xcb78a96534120, 0xcb78a95643120, 0xcb78a95634120, 0xcb789a6543120, 0xcb789a6534120, 0xcb789a5643120, 0xcb789a5634120, 0xcba9658743120, 0xcba9658734120, 0xcba9657843120, 0xcba9657834120, 0xcba9568743120, 0xcba9568734120, 0xcba9567843120, 0xcba9567834120, 0xcb9a658743120, 0xcb9a658734120, 0xcb9a657843120, 0xcb9a657834120, 0xcb9a568743120, 0xcb9a568734120, 0xcb9a567843120, 0xcb9a567834120, 0xcb65a98743120, 0xcb65a98734120, 0xcb65a97843120, 0xcb65a97834120, 0xcb659a8743120, 0xcb659a8734120, 0xcb659a7843120, 0xcb659a7834120, 0xcb56a98743120, 0xcb56a98734120, 0xcb56a97843120, 0xcb56a97834120, 0xcb569a8743120, 0xcb569a8734120, 0xcb569a7843120, 0xcb569a7834120, 0xcb8765a943120, 0xcb8765a934120, 0xcb87659a43120, 0xcb87659a34120, 0xcb8756a943120, 0xcb8756a934120, 0xcb87569a43120, 0xcb87569a34120, 0xcb7865a943120, 0xcb7865a934120, 0xcb78659a43120, 0xcb78659a34120, 0xcb7856a943120, 0xcb7856a934120, 0xcb78569a43120, 0xcb78569a34120, 0xcb6587a943120, 0xcb6587a934120, 0xcb65879a43120, 0xcb65879a34120, 0xcb6578a943120, 0xcb6578a934120, 0xcb65789a43120, 0xcb65789a34120, 0xcb5687a943120, 0xcb5687a934120, 0xcb56879a43120, 0xcb56879a34120, 0xcb5678a943120, 0xcb5678a934120, 0xcb56789a43120, 0xcb56789a34120, 0xcba9874365120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part5_checked : part5.all (fun c => decide (Check c)) = true := by decide +kernel

private def part6 : List Nat := [0xcba9874356120, 0xcba9873465120, 0xcba9873456120, 0xcba9784365120, 0xcba9784356120, 0xcba9783465120, 0xcba9783456120, 0xcb9a874365120, 0xcb9a874356120, 0xcb9a873465120, 0xcb9a873456120, 0xcb9a784365120, 0xcb9a784356120, 0xcb9a783465120, 0xcb9a783456120, 0xcb87a94365120, 0xcb87a94356120, 0xcb87a93465120, 0xcb87a93456120, 0xcb879a4365120, 0xcb879a4356120, 0xcb879a3465120, 0xcb879a3456120, 0xcb78a94365120, 0xcb78a94356120, 0xcb78a93465120, 0xcb78a93456120, 0xcb789a4365120, 0xcb789a4356120, 0xcb789a3465120, 0xcb789a3456120, 0xcba9438765120, 0xcba9438756120, 0xcba9437865120, 0xcba9437856120, 0xcba9348765120, 0xcba9348756120, 0xcba9347865120, 0xcba9347856120, 0xcb9a438765120, 0xcb9a438756120, 0xcb9a437865120, 0xcb9a437856120, 0xcb9a348765120, 0xcb9a348756120, 0xcb9a347865120, 0xcb9a347856120, 0xcb43a98765120, 0xcb43a98756120, 0xcb43a97865120, 0xcb43a97856120, 0xcb439a8765120, 0xcb439a8756120, 0xcb439a7865120, 0xcb439a7856120, 0xcb34a98765120, 0xcb34a98756120, 0xcb34a97865120, 0xcb34a97856120, 0xcb349a8765120, 0xcb349a8756120, 0xcb349a7865120, 0xcb349a7856120, 0xcb8743a965120, 0xcb8743a956120, 0xcb87439a65120, 0xcb87439a56120, 0xcb8734a965120, 0xcb8734a956120, 0xcb87349a65120, 0xcb87349a56120, 0xcb7843a965120, 0xcb7843a956120, 0xcb78439a65120, 0xcb78439a56120, 0xcb7834a965120, 0xcb7834a956120, 0xcb78349a65120, 0xcb78349a56120, 0xcb4387a965120, 0xcb4387a956120, 0xcb43879a65120, 0xcb43879a56120, 0xcb4378a965120, 0xcb4378a956120, 0xcb43789a65120, 0xcb43789a56120, 0xcb3487a965120, 0xcb3487a956120, 0xcb34879a65120, 0xcb34879a56120, 0xcb3478a965120, 0xcb3478a956120, 0xcb34789a65120, 0xcb34789a56120, 0xcba9654387120, 0xcba9654378120, 0xcba9653487120, 0xcba9653478120, 0xcba9564387120, 0xcba9564378120, 0xcba9563487120, 0xcba9563478120, 0xcb9a654387120, 0xcb9a654378120, 0xcb9a653487120, 0xcb9a653478120, 0xcb9a564387120, 0xcb9a564378120, 0xcb9a563487120, 0xcb9a563478120, 0xcb65a94387120, 0xcb65a94378120, 0xcb65a93487120, 0xcb65a93478120, 0xcb659a4387120, 0xcb659a4378120, 0xcb659a3487120, 0xcb659a3478120, 0xcb56a94387120, 0xcb56a94378120, 0xcb56a93487120, 0xcb56a93478120, 0xcb569a4387120, 0xcb569a4378120, 0xcb569a3487120, 0xcb569a3478120, 0xcba9436587120, 0xcba9436578120, 0xcba9435687120, 0xcba9435678120, 0xcba9346587120, 0xcba9346578120, 0xcba9345687120, 0xcba9345678120, 0xcb9a436587120, 0xcb9a436578120, 0xcb9a435687120, 0xcb9a435678120, 0xcb9a346587120, 0xcb9a346578120, 0xcb9a345687120, 0xcb9a345678120, 0xcb43a96587120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part6_checked : part6.all (fun c => decide (Check c)) = true := by decide +kernel

private def part7 : List Nat := [0xcb43a96578120, 0xcb43a95687120, 0xcb43a95678120, 0xcb439a6587120, 0xcb439a6578120, 0xcb439a5687120, 0xcb439a5678120, 0xcb34a96587120, 0xcb34a96578120, 0xcb34a95687120, 0xcb34a95678120, 0xcb349a6587120, 0xcb349a6578120, 0xcb349a5687120, 0xcb349a5678120, 0xcb6543a987120, 0xcb6543a978120, 0xcb65439a87120, 0xcb65439a78120, 0xcb6534a987120, 0xcb6534a978120, 0xcb65349a87120, 0xcb65349a78120, 0xcb5643a987120, 0xcb5643a978120, 0xcb56439a87120, 0xcb56439a78120, 0xcb5634a987120, 0xcb5634a978120, 0xcb56349a87120, 0xcb56349a78120, 0xcb4365a987120, 0xcb4365a978120, 0xcb43659a87120, 0xcb43659a78120, 0xcb4356a987120, 0xcb4356a978120, 0xcb43569a87120, 0xcb43569a78120, 0xcb3465a987120, 0xcb3465a978120, 0xcb34659a87120, 0xcb34659a78120, 0xcb3456a987120, 0xcb3456a978120, 0xcb34569a87120, 0xcb34569a78120, 0xcb876543a9120, 0xcb8765439a120, 0xcb876534a9120, 0xcb8765349a120, 0xcb875643a9120, 0xcb8756439a120, 0xcb875634a9120, 0xcb8756349a120, 0xcb786543a9120, 0xcb7865439a120, 0xcb786534a9120, 0xcb7865349a120, 0xcb785643a9120, 0xcb7856439a120, 0xcb785634a9120, 0xcb7856349a120, 0xcb658743a9120, 0xcb6587439a120, 0xcb658734a9120, 0xcb6587349a120, 0xcb657843a9120, 0xcb6578439a120, 0xcb657834a9120, 0xcb6578349a120, 0xcb568743a9120, 0xcb5687439a120, 0xcb568734a9120, 0xcb5687349a120, 0xcb567843a9120, 0xcb5678439a120, 0xcb567834a9120, 0xcb5678349a120, 0xcb874365a9120, 0xcb8743659a120, 0xcb874356a9120, 0xcb8743569a120, 0xcb873465a9120, 0xcb8734659a120, 0xcb873456a9120, 0xcb8734569a120, 0xcb784365a9120, 0xcb7843659a120, 0xcb784356a9120, 0xcb7843569a120, 0xcb783465a9120, 0xcb7834659a120, 0xcb783456a9120, 0xcb7834569a120, 0xcb438765a9120, 0xcb4387659a120, 0xcb438756a9120, 0xcb4387569a120, 0xcb437865a9120, 0xcb4378659a120, 0xcb437856a9120, 0xcb4378569a120, 0xcb348765a9120, 0xcb3487659a120, 0xcb348756a9120, 0xcb3487569a120, 0xcb347865a9120, 0xcb3478659a120, 0xcb347856a9120, 0xcb3478569a120, 0xcb654387a9120, 0xcb6543879a120, 0xcb654378a9120, 0xcb6543789a120, 0xcb653487a9120, 0xcb6534879a120, 0xcb653478a9120, 0xcb6534789a120, 0xcb564387a9120, 0xcb5643879a120, 0xcb564378a9120, 0xcb5643789a120, 0xcb563487a9120, 0xcb5634879a120, 0xcb563478a9120, 0xcb5634789a120, 0xcb436587a9120, 0xcb4365879a120, 0xcb436578a9120, 0xcb4365789a120, 0xcb435687a9120, 0xcb4356879a120, 0xcb435678a9120, 0xcb4356789a120, 0xcb346587a9120, 0xcb3465879a120, 0xcb346578a9120, 0xcb3465789a120, 0xcb345687a9120, 0xcb3456879a120, 0xcb345678a9120, 0xcb3456789a120, 0xc1a9876543b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part7_checked : part7.all (fun c => decide (Check c)) = true := by decide +kernel

private def part8 : List Nat := [0xc1a9876534b20, 0xc1a9875643b20, 0xc1a9875634b20, 0xc1a9786543b20, 0xc1a9786534b20, 0xc1a9785643b20, 0xc1a9785634b20, 0xc19a876543b20, 0xc19a876534b20, 0xc19a875643b20, 0xc19a875634b20, 0xc19a786543b20, 0xc19a786534b20, 0xc19a785643b20, 0xc19a785634b20, 0xc187a96543b20, 0xc187a96534b20, 0xc187a95643b20, 0xc187a95634b20, 0xc1879a6543b20, 0xc1879a6534b20, 0xc1879a5643b20, 0xc1879a5634b20, 0xc178a96543b20, 0xc178a96534b20, 0xc178a95643b20, 0xc178a95634b20, 0xc1789a6543b20, 0xc1789a6534b20, 0xc1789a5643b20, 0xc1789a5634b20, 0xc1a9658743b20, 0xc1a9658734b20, 0xc1a9657843b20, 0xc1a9657834b20, 0xc1a9568743b20, 0xc1a9568734b20, 0xc1a9567843b20, 0xc1a9567834b20, 0xc19a658743b20, 0xc19a658734b20, 0xc19a657843b20, 0xc19a657834b20, 0xc19a568743b20, 0xc19a568734b20, 0xc19a567843b20, 0xc19a567834b20, 0xc165a98743b20, 0xc165a98734b20, 0xc165a97843b20, 0xc165a97834b20, 0xc1659a8743b20, 0xc1659a8734b20, 0xc1659a7843b20, 0xc1659a7834b20, 0xc156a98743b20, 0xc156a98734b20, 0xc156a97843b20, 0xc156a97834b20, 0xc1569a8743b20, 0xc1569a8734b20, 0xc1569a7843b20, 0xc1569a7834b20, 0xc18765a943b20, 0xc18765a934b20, 0xc187659a43b20, 0xc187659a34b20, 0xc18756a943b20, 0xc18756a934b20, 0xc187569a43b20, 0xc187569a34b20, 0xc17865a943b20, 0xc17865a934b20, 0xc178659a43b20, 0xc178659a34b20, 0xc17856a943b20, 0xc17856a934b20, 0xc178569a43b20, 0xc178569a34b20, 0xc16587a943b20, 0xc16587a934b20, 0xc165879a43b20, 0xc165879a34b20, 0xc16578a943b20, 0xc16578a934b20, 0xc165789a43b20, 0xc165789a34b20, 0xc15687a943b20, 0xc15687a934b20, 0xc156879a43b20, 0xc156879a34b20, 0xc15678a943b20, 0xc15678a934b20, 0xc156789a43b20, 0xc156789a34b20, 0xc1a9874365b20, 0xc1a9874356b20, 0xc1a9873465b20, 0xc1a9873456b20, 0xc1a9784365b20, 0xc1a9784356b20, 0xc1a9783465b20, 0xc1a9783456b20, 0xc19a874365b20, 0xc19a874356b20, 0xc19a873465b20, 0xc19a873456b20, 0xc19a784365b20, 0xc19a784356b20, 0xc19a783465b20, 0xc19a783456b20, 0xc187a94365b20, 0xc187a94356b20, 0xc187a93465b20, 0xc187a93456b20, 0xc1879a4365b20, 0xc1879a4356b20, 0xc1879a3465b20, 0xc1879a3456b20, 0xc178a94365b20, 0xc178a94356b20, 0xc178a93465b20, 0xc178a93456b20, 0xc1789a4365b20, 0xc1789a4356b20, 0xc1789a3465b20, 0xc1789a3456b20, 0xc1a9438765b20, 0xc1a9438756b20, 0xc1a9437865b20, 0xc1a9437856b20, 0xc1a9348765b20, 0xc1a9348756b20, 0xc1a9347865b20, 0xc1a9347856b20, 0xc19a438765b20, 0xc19a438756b20, 0xc19a437865b20, 0xc19a437856b20, 0xc19a348765b20, 0xc19a348756b20, 0xc19a347865b20, 0xc19a347856b20, 0xc143a98765b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part8_checked : part8.all (fun c => decide (Check c)) = true := by decide +kernel

private def part9 : List Nat := [0xc143a98756b20, 0xc143a97865b20, 0xc143a97856b20, 0xc1439a8765b20, 0xc1439a8756b20, 0xc1439a7865b20, 0xc1439a7856b20, 0xc134a98765b20, 0xc134a98756b20, 0xc134a97865b20, 0xc134a97856b20, 0xc1349a8765b20, 0xc1349a8756b20, 0xc1349a7865b20, 0xc1349a7856b20, 0xc18743a965b20, 0xc18743a956b20, 0xc187439a65b20, 0xc187439a56b20, 0xc18734a965b20, 0xc18734a956b20, 0xc187349a65b20, 0xc187349a56b20, 0xc17843a965b20, 0xc17843a956b20, 0xc178439a65b20, 0xc178439a56b20, 0xc17834a965b20, 0xc17834a956b20, 0xc178349a65b20, 0xc178349a56b20, 0xc14387a965b20, 0xc14387a956b20, 0xc143879a65b20, 0xc143879a56b20, 0xc14378a965b20, 0xc14378a956b20, 0xc143789a65b20, 0xc143789a56b20, 0xc13487a965b20, 0xc13487a956b20, 0xc134879a65b20, 0xc134879a56b20, 0xc13478a965b20, 0xc13478a956b20, 0xc134789a65b20, 0xc134789a56b20, 0xc1a9654387b20, 0xc1a9654378b20, 0xc1a9653487b20, 0xc1a9653478b20, 0xc1a9564387b20, 0xc1a9564378b20, 0xc1a9563487b20, 0xc1a9563478b20, 0xc19a654387b20, 0xc19a654378b20, 0xc19a653487b20, 0xc19a653478b20, 0xc19a564387b20, 0xc19a564378b20, 0xc19a563487b20, 0xc19a563478b20, 0xc165a94387b20, 0xc165a94378b20, 0xc165a93487b20, 0xc165a93478b20, 0xc1659a4387b20, 0xc1659a4378b20, 0xc1659a3487b20, 0xc1659a3478b20, 0xc156a94387b20, 0xc156a94378b20, 0xc156a93487b20, 0xc156a93478b20, 0xc1569a4387b20, 0xc1569a4378b20, 0xc1569a3487b20, 0xc1569a3478b20, 0xc1a9436587b20, 0xc1a9436578b20, 0xc1a9435687b20, 0xc1a9435678b20, 0xc1a9346587b20, 0xc1a9346578b20, 0xc1a9345687b20, 0xc1a9345678b20, 0xc19a436587b20, 0xc19a436578b20, 0xc19a435687b20, 0xc19a435678b20, 0xc19a346587b20, 0xc19a346578b20, 0xc19a345687b20, 0xc19a345678b20, 0xc143a96587b20, 0xc143a96578b20, 0xc143a95687b20, 0xc143a95678b20, 0xc1439a6587b20, 0xc1439a6578b20, 0xc1439a5687b20, 0xc1439a5678b20, 0xc134a96587b20, 0xc134a96578b20, 0xc134a95687b20, 0xc134a95678b20, 0xc1349a6587b20, 0xc1349a6578b20, 0xc1349a5687b20, 0xc1349a5678b20, 0xc16543a987b20, 0xc16543a978b20, 0xc165439a87b20, 0xc165439a78b20, 0xc16534a987b20, 0xc16534a978b20, 0xc165349a87b20, 0xc165349a78b20, 0xc15643a987b20, 0xc15643a978b20, 0xc156439a87b20, 0xc156439a78b20, 0xc15634a987b20, 0xc15634a978b20, 0xc156349a87b20, 0xc156349a78b20, 0xc14365a987b20, 0xc14365a978b20, 0xc143659a87b20, 0xc143659a78b20, 0xc14356a987b20, 0xc14356a978b20, 0xc143569a87b20, 0xc143569a78b20, 0xc13465a987b20, 0xc13465a978b20, 0xc134659a87b20, 0xc134659a78b20, 0xc13456a987b20, 0xc13456a978b20, 0xc134569a87b20, 0xc134569a78b20, 0xc1876543a9b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part9_checked : part9.all (fun c => decide (Check c)) = true := by decide +kernel

private def part10 : List Nat := [0xc18765439ab20, 0xc1876534a9b20, 0xc18765349ab20, 0xc1875643a9b20, 0xc18756439ab20, 0xc1875634a9b20, 0xc18756349ab20, 0xc1786543a9b20, 0xc17865439ab20, 0xc1786534a9b20, 0xc17865349ab20, 0xc1785643a9b20, 0xc17856439ab20, 0xc1785634a9b20, 0xc17856349ab20, 0xc1658743a9b20, 0xc16587439ab20, 0xc1658734a9b20, 0xc16587349ab20, 0xc1657843a9b20, 0xc16578439ab20, 0xc1657834a9b20, 0xc16578349ab20, 0xc1568743a9b20, 0xc15687439ab20, 0xc1568734a9b20, 0xc15687349ab20, 0xc1567843a9b20, 0xc15678439ab20, 0xc1567834a9b20, 0xc15678349ab20, 0xc1874365a9b20, 0xc18743659ab20, 0xc1874356a9b20, 0xc18743569ab20, 0xc1873465a9b20, 0xc18734659ab20, 0xc1873456a9b20, 0xc18734569ab20, 0xc1784365a9b20, 0xc17843659ab20, 0xc1784356a9b20, 0xc17843569ab20, 0xc1783465a9b20, 0xc17834659ab20, 0xc1783456a9b20, 0xc17834569ab20, 0xc1438765a9b20, 0xc14387659ab20, 0xc1438756a9b20, 0xc14387569ab20, 0xc1437865a9b20, 0xc14378659ab20, 0xc1437856a9b20, 0xc14378569ab20, 0xc1348765a9b20, 0xc13487659ab20, 0xc1348756a9b20, 0xc13487569ab20, 0xc1347865a9b20, 0xc13478659ab20, 0xc1347856a9b20, 0xc13478569ab20, 0xc1654387a9b20, 0xc16543879ab20, 0xc1654378a9b20, 0xc16543789ab20, 0xc1653487a9b20, 0xc16534879ab20, 0xc1653478a9b20, 0xc16534789ab20, 0xc1564387a9b20, 0xc15643879ab20, 0xc1564378a9b20, 0xc15643789ab20, 0xc1563487a9b20, 0xc15634879ab20, 0xc1563478a9b20, 0xc15634789ab20, 0xc1436587a9b20, 0xc14365879ab20, 0xc1436578a9b20, 0xc14365789ab20, 0xc1435687a9b20, 0xc14356879ab20, 0xc1435678a9b20, 0xc14356789ab20, 0xc1346587a9b20, 0xc13465879ab20, 0xc1346578a9b20, 0xc13465789ab20, 0xc1345687a9b20, 0xc13456879ab20, 0xc1345678a9b20, 0xc13456789ab20, 0xc2a98765431b0, 0xc2a98765341b0, 0xc2a98756431b0, 0xc2a98756341b0, 0xc2a97865431b0, 0xc2a97865341b0, 0xc2a97856431b0, 0xc2a97856341b0, 0xc29a8765431b0, 0xc29a8765341b0, 0xc29a8756431b0, 0xc29a8756341b0, 0xc29a7865431b0, 0xc29a7865341b0, 0xc29a7856431b0, 0xc29a7856341b0, 0xc287a965431b0, 0xc287a965341b0, 0xc287a956431b0, 0xc287a956341b0, 0xc2879a65431b0, 0xc2879a65341b0, 0xc2879a56431b0, 0xc2879a56341b0, 0xc278a965431b0, 0xc278a965341b0, 0xc278a956431b0, 0xc278a956341b0, 0xc2789a65431b0, 0xc2789a65341b0, 0xc2789a56431b0, 0xc2789a56341b0, 0xc2a96587431b0, 0xc2a96587341b0, 0xc2a96578431b0, 0xc2a96578341b0, 0xc2a95687431b0, 0xc2a95687341b0, 0xc2a95678431b0, 0xc2a95678341b0, 0xc29a6587431b0, 0xc29a6587341b0, 0xc29a6578431b0, 0xc29a6578341b0, 0xc29a5687431b0, 0xc29a5687341b0, 0xc29a5678431b0, 0xc29a5678341b0, 0xc265a987431b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part10_checked : part10.all (fun c => decide (Check c)) = true := by decide +kernel

private def part11 : List Nat := [0xc265a987341b0, 0xc265a978431b0, 0xc265a978341b0, 0xc2659a87431b0, 0xc2659a87341b0, 0xc2659a78431b0, 0xc2659a78341b0, 0xc256a987431b0, 0xc256a987341b0, 0xc256a978431b0, 0xc256a978341b0, 0xc2569a87431b0, 0xc2569a87341b0, 0xc2569a78431b0, 0xc2569a78341b0, 0xc28765a9431b0, 0xc28765a9341b0, 0xc287659a431b0, 0xc287659a341b0, 0xc28756a9431b0, 0xc28756a9341b0, 0xc287569a431b0, 0xc287569a341b0, 0xc27865a9431b0, 0xc27865a9341b0, 0xc278659a431b0, 0xc278659a341b0, 0xc27856a9431b0, 0xc27856a9341b0, 0xc278569a431b0, 0xc278569a341b0, 0xc26587a9431b0, 0xc26587a9341b0, 0xc265879a431b0, 0xc265879a341b0, 0xc26578a9431b0, 0xc26578a9341b0, 0xc265789a431b0, 0xc265789a341b0, 0xc25687a9431b0, 0xc25687a9341b0, 0xc256879a431b0, 0xc256879a341b0, 0xc25678a9431b0, 0xc25678a9341b0, 0xc256789a431b0, 0xc256789a341b0, 0xc2a98743651b0, 0xc2a98743561b0, 0xc2a98734651b0, 0xc2a98734561b0, 0xc2a97843651b0, 0xc2a97843561b0, 0xc2a97834651b0, 0xc2a97834561b0, 0xc29a8743651b0, 0xc29a8743561b0, 0xc29a8734651b0, 0xc29a8734561b0, 0xc29a7843651b0, 0xc29a7843561b0, 0xc29a7834651b0, 0xc29a7834561b0, 0xc287a943651b0, 0xc287a943561b0, 0xc287a934651b0, 0xc287a934561b0, 0xc2879a43651b0, 0xc2879a43561b0, 0xc2879a34651b0, 0xc2879a34561b0, 0xc278a943651b0, 0xc278a943561b0, 0xc278a934651b0, 0xc278a934561b0, 0xc2789a43651b0, 0xc2789a43561b0, 0xc2789a34651b0, 0xc2789a34561b0, 0xc2a94387651b0, 0xc2a94387561b0, 0xc2a94378651b0, 0xc2a94378561b0, 0xc2a93487651b0, 0xc2a93487561b0, 0xc2a93478651b0, 0xc2a93478561b0, 0xc29a4387651b0, 0xc29a4387561b0, 0xc29a4378651b0, 0xc29a4378561b0, 0xc29a3487651b0, 0xc29a3487561b0, 0xc29a3478651b0, 0xc29a3478561b0, 0xc243a987651b0, 0xc243a987561b0, 0xc243a978651b0, 0xc243a978561b0, 0xc2439a87651b0, 0xc2439a87561b0, 0xc2439a78651b0, 0xc2439a78561b0, 0xc234a987651b0, 0xc234a987561b0, 0xc234a978651b0, 0xc234a978561b0, 0xc2349a87651b0, 0xc2349a87561b0, 0xc2349a78651b0, 0xc2349a78561b0, 0xc28743a9651b0, 0xc28743a9561b0, 0xc287439a651b0, 0xc287439a561b0, 0xc28734a9651b0, 0xc28734a9561b0, 0xc287349a651b0, 0xc287349a561b0, 0xc27843a9651b0, 0xc27843a9561b0, 0xc278439a651b0, 0xc278439a561b0, 0xc27834a9651b0, 0xc27834a9561b0, 0xc278349a651b0, 0xc278349a561b0, 0xc24387a9651b0, 0xc24387a9561b0, 0xc243879a651b0, 0xc243879a561b0, 0xc24378a9651b0, 0xc24378a9561b0, 0xc243789a651b0, 0xc243789a561b0, 0xc23487a9651b0, 0xc23487a9561b0, 0xc234879a651b0, 0xc234879a561b0, 0xc23478a9651b0, 0xc23478a9561b0, 0xc234789a651b0, 0xc234789a561b0, 0xc2a96543871b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part11_checked : part11.all (fun c => decide (Check c)) = true := by decide +kernel

private def part12 : List Nat := [0xc2a96543781b0, 0xc2a96534871b0, 0xc2a96534781b0, 0xc2a95643871b0, 0xc2a95643781b0, 0xc2a95634871b0, 0xc2a95634781b0, 0xc29a6543871b0, 0xc29a6543781b0, 0xc29a6534871b0, 0xc29a6534781b0, 0xc29a5643871b0, 0xc29a5643781b0, 0xc29a5634871b0, 0xc29a5634781b0, 0xc265a943871b0, 0xc265a943781b0, 0xc265a934871b0, 0xc265a934781b0, 0xc2659a43871b0, 0xc2659a43781b0, 0xc2659a34871b0, 0xc2659a34781b0, 0xc256a943871b0, 0xc256a943781b0, 0xc256a934871b0, 0xc256a934781b0, 0xc2569a43871b0, 0xc2569a43781b0, 0xc2569a34871b0, 0xc2569a34781b0, 0xc2a94365871b0, 0xc2a94365781b0, 0xc2a94356871b0, 0xc2a94356781b0, 0xc2a93465871b0, 0xc2a93465781b0, 0xc2a93456871b0, 0xc2a93456781b0, 0xc29a4365871b0, 0xc29a4365781b0, 0xc29a4356871b0, 0xc29a4356781b0, 0xc29a3465871b0, 0xc29a3465781b0, 0xc29a3456871b0, 0xc29a3456781b0, 0xc243a965871b0, 0xc243a965781b0, 0xc243a956871b0, 0xc243a956781b0, 0xc2439a65871b0, 0xc2439a65781b0, 0xc2439a56871b0, 0xc2439a56781b0, 0xc234a965871b0, 0xc234a965781b0, 0xc234a956871b0, 0xc234a956781b0, 0xc2349a65871b0, 0xc2349a65781b0, 0xc2349a56871b0, 0xc2349a56781b0, 0xc26543a9871b0, 0xc26543a9781b0, 0xc265439a871b0, 0xc265439a781b0, 0xc26534a9871b0, 0xc26534a9781b0, 0xc265349a871b0, 0xc265349a781b0, 0xc25643a9871b0, 0xc25643a9781b0, 0xc256439a871b0, 0xc256439a781b0, 0xc25634a9871b0, 0xc25634a9781b0, 0xc256349a871b0, 0xc256349a781b0, 0xc24365a9871b0, 0xc24365a9781b0, 0xc243659a871b0, 0xc243659a781b0, 0xc24356a9871b0, 0xc24356a9781b0, 0xc243569a871b0, 0xc243569a781b0, 0xc23465a9871b0, 0xc23465a9781b0, 0xc234659a871b0, 0xc234659a781b0, 0xc23456a9871b0, 0xc23456a9781b0, 0xc234569a871b0, 0xc234569a781b0, 0xc2876543a91b0, 0xc28765439a1b0, 0xc2876534a91b0, 0xc28765349a1b0, 0xc2875643a91b0, 0xc28756439a1b0, 0xc2875634a91b0, 0xc28756349a1b0, 0xc2786543a91b0, 0xc27865439a1b0, 0xc2786534a91b0, 0xc27865349a1b0, 0xc2785643a91b0, 0xc27856439a1b0, 0xc2785634a91b0, 0xc27856349a1b0, 0xc2658743a91b0, 0xc26587439a1b0, 0xc2658734a91b0, 0xc26587349a1b0, 0xc2657843a91b0, 0xc26578439a1b0, 0xc2657834a91b0, 0xc26578349a1b0, 0xc2568743a91b0, 0xc25687439a1b0, 0xc2568734a91b0, 0xc25687349a1b0, 0xc2567843a91b0, 0xc25678439a1b0, 0xc2567834a91b0, 0xc25678349a1b0, 0xc2874365a91b0, 0xc28743659a1b0, 0xc2874356a91b0, 0xc28743569a1b0, 0xc2873465a91b0, 0xc28734659a1b0, 0xc2873456a91b0, 0xc28734569a1b0, 0xc2784365a91b0, 0xc27843659a1b0, 0xc2784356a91b0, 0xc27843569a1b0, 0xc2783465a91b0, 0xc27834659a1b0, 0xc2783456a91b0, 0xc27834569a1b0, 0xc2438765a91b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part12_checked : part12.all (fun c => decide (Check c)) = true := by decide +kernel

private def part13 : List Nat := [0xc24387659a1b0, 0xc2438756a91b0, 0xc24387569a1b0, 0xc2437865a91b0, 0xc24378659a1b0, 0xc2437856a91b0, 0xc24378569a1b0, 0xc2348765a91b0, 0xc23487659a1b0, 0xc2348756a91b0, 0xc23487569a1b0, 0xc2347865a91b0, 0xc23478659a1b0, 0xc2347856a91b0, 0xc23478569a1b0, 0xc2654387a91b0, 0xc26543879a1b0, 0xc2654378a91b0, 0xc26543789a1b0, 0xc2653487a91b0, 0xc26534879a1b0, 0xc2653478a91b0, 0xc26534789a1b0, 0xc2564387a91b0, 0xc25643879a1b0, 0xc2564378a91b0, 0xc25643789a1b0, 0xc2563487a91b0, 0xc25634879a1b0, 0xc2563478a91b0, 0xc25634789a1b0, 0xc2436587a91b0, 0xc24365879a1b0, 0xc2436578a91b0, 0xc24365789a1b0, 0xc2435687a91b0, 0xc24356879a1b0, 0xc2435678a91b0, 0xc24356789a1b0, 0xc2346587a91b0, 0xc23465879a1b0, 0xc2346578a91b0, 0xc23465789a1b0, 0xc2345687a91b0, 0xc23456879a1b0, 0xc2345678a91b0, 0xc23456789a1b0, 0xc1a98765432b0, 0xc1a98765342b0, 0xc1a98756432b0, 0xc1a98756342b0, 0xc1a97865432b0, 0xc1a97865342b0, 0xc1a97856432b0, 0xc1a97856342b0, 0xc19a8765432b0, 0xc19a8765342b0, 0xc19a8756432b0, 0xc19a8756342b0, 0xc19a7865432b0, 0xc19a7865342b0, 0xc19a7856432b0, 0xc19a7856342b0, 0xc187a965432b0, 0xc187a965342b0, 0xc187a956432b0, 0xc187a956342b0, 0xc1879a65432b0, 0xc1879a65342b0, 0xc1879a56432b0, 0xc1879a56342b0, 0xc178a965432b0, 0xc178a965342b0, 0xc178a956432b0, 0xc178a956342b0, 0xc1789a65432b0, 0xc1789a65342b0, 0xc1789a56432b0, 0xc1789a56342b0, 0xc1a96587432b0, 0xc1a96587342b0, 0xc1a96578432b0, 0xc1a96578342b0, 0xc1a95687432b0, 0xc1a95687342b0, 0xc1a95678432b0, 0xc1a95678342b0, 0xc19a6587432b0, 0xc19a6587342b0, 0xc19a6578432b0, 0xc19a6578342b0, 0xc19a5687432b0, 0xc19a5687342b0, 0xc19a5678432b0, 0xc19a5678342b0, 0xc165a987432b0, 0xc165a987342b0, 0xc165a978432b0, 0xc165a978342b0, 0xc1659a87432b0, 0xc1659a87342b0, 0xc1659a78432b0, 0xc1659a78342b0, 0xc156a987432b0, 0xc156a987342b0, 0xc156a978432b0, 0xc156a978342b0, 0xc1569a87432b0, 0xc1569a87342b0, 0xc1569a78432b0, 0xc1569a78342b0, 0xc18765a9432b0, 0xc18765a9342b0, 0xc187659a432b0, 0xc187659a342b0, 0xc18756a9432b0, 0xc18756a9342b0, 0xc187569a432b0, 0xc187569a342b0, 0xc17865a9432b0, 0xc17865a9342b0, 0xc178659a432b0, 0xc178659a342b0, 0xc17856a9432b0, 0xc17856a9342b0, 0xc178569a432b0, 0xc178569a342b0, 0xc16587a9432b0, 0xc16587a9342b0, 0xc165879a432b0, 0xc165879a342b0, 0xc16578a9432b0, 0xc16578a9342b0, 0xc165789a432b0, 0xc165789a342b0, 0xc15687a9432b0, 0xc15687a9342b0, 0xc156879a432b0, 0xc156879a342b0, 0xc15678a9432b0, 0xc15678a9342b0, 0xc156789a432b0, 0xc156789a342b0, 0xc1a98743652b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part13_checked : part13.all (fun c => decide (Check c)) = true := by decide +kernel

private def part14 : List Nat := [0xc1a98743562b0, 0xc1a98734652b0, 0xc1a98734562b0, 0xc1a97843652b0, 0xc1a97843562b0, 0xc1a97834652b0, 0xc1a97834562b0, 0xc19a8743652b0, 0xc19a8743562b0, 0xc19a8734652b0, 0xc19a8734562b0, 0xc19a7843652b0, 0xc19a7843562b0, 0xc19a7834652b0, 0xc19a7834562b0, 0xc187a943652b0, 0xc187a943562b0, 0xc187a934652b0, 0xc187a934562b0, 0xc1879a43652b0, 0xc1879a43562b0, 0xc1879a34652b0, 0xc1879a34562b0, 0xc178a943652b0, 0xc178a943562b0, 0xc178a934652b0, 0xc178a934562b0, 0xc1789a43652b0, 0xc1789a43562b0, 0xc1789a34652b0, 0xc1789a34562b0, 0xc1a94387652b0, 0xc1a94387562b0, 0xc1a94378652b0, 0xc1a94378562b0, 0xc1a93487652b0, 0xc1a93487562b0, 0xc1a93478652b0, 0xc1a93478562b0, 0xc19a4387652b0, 0xc19a4387562b0, 0xc19a4378652b0, 0xc19a4378562b0, 0xc19a3487652b0, 0xc19a3487562b0, 0xc19a3478652b0, 0xc19a3478562b0, 0xc143a987652b0, 0xc143a987562b0, 0xc143a978652b0, 0xc143a978562b0, 0xc1439a87652b0, 0xc1439a87562b0, 0xc1439a78652b0, 0xc1439a78562b0, 0xc134a987652b0, 0xc134a987562b0, 0xc134a978652b0, 0xc134a978562b0, 0xc1349a87652b0, 0xc1349a87562b0, 0xc1349a78652b0, 0xc1349a78562b0, 0xc18743a9652b0, 0xc18743a9562b0, 0xc187439a652b0, 0xc187439a562b0, 0xc18734a9652b0, 0xc18734a9562b0, 0xc187349a652b0, 0xc187349a562b0, 0xc17843a9652b0, 0xc17843a9562b0, 0xc178439a652b0, 0xc178439a562b0, 0xc17834a9652b0, 0xc17834a9562b0, 0xc178349a652b0, 0xc178349a562b0, 0xc14387a9652b0, 0xc14387a9562b0, 0xc143879a652b0, 0xc143879a562b0, 0xc14378a9652b0, 0xc14378a9562b0, 0xc143789a652b0, 0xc143789a562b0, 0xc13487a9652b0, 0xc13487a9562b0, 0xc134879a652b0, 0xc134879a562b0, 0xc13478a9652b0, 0xc13478a9562b0, 0xc134789a652b0, 0xc134789a562b0, 0xc1a96543872b0, 0xc1a96543782b0, 0xc1a96534872b0, 0xc1a96534782b0, 0xc1a95643872b0, 0xc1a95643782b0, 0xc1a95634872b0, 0xc1a95634782b0, 0xc19a6543872b0, 0xc19a6543782b0, 0xc19a6534872b0, 0xc19a6534782b0, 0xc19a5643872b0, 0xc19a5643782b0, 0xc19a5634872b0, 0xc19a5634782b0, 0xc165a943872b0, 0xc165a943782b0, 0xc165a934872b0, 0xc165a934782b0, 0xc1659a43872b0, 0xc1659a43782b0, 0xc1659a34872b0, 0xc1659a34782b0, 0xc156a943872b0, 0xc156a943782b0, 0xc156a934872b0, 0xc156a934782b0, 0xc1569a43872b0, 0xc1569a43782b0, 0xc1569a34872b0, 0xc1569a34782b0, 0xc1a94365872b0, 0xc1a94365782b0, 0xc1a94356872b0, 0xc1a94356782b0, 0xc1a93465872b0, 0xc1a93465782b0, 0xc1a93456872b0, 0xc1a93456782b0, 0xc19a4365872b0, 0xc19a4365782b0, 0xc19a4356872b0, 0xc19a4356782b0, 0xc19a3465872b0, 0xc19a3465782b0, 0xc19a3456872b0, 0xc19a3456782b0, 0xc143a965872b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part14_checked : part14.all (fun c => decide (Check c)) = true := by decide +kernel

private def part15 : List Nat := [0xc143a965782b0, 0xc143a956872b0, 0xc143a956782b0, 0xc1439a65872b0, 0xc1439a65782b0, 0xc1439a56872b0, 0xc1439a56782b0, 0xc134a965872b0, 0xc134a965782b0, 0xc134a956872b0, 0xc134a956782b0, 0xc1349a65872b0, 0xc1349a65782b0, 0xc1349a56872b0, 0xc1349a56782b0, 0xc16543a9872b0, 0xc16543a9782b0, 0xc165439a872b0, 0xc165439a782b0, 0xc16534a9872b0, 0xc16534a9782b0, 0xc165349a872b0, 0xc165349a782b0, 0xc15643a9872b0, 0xc15643a9782b0, 0xc156439a872b0, 0xc156439a782b0, 0xc15634a9872b0, 0xc15634a9782b0, 0xc156349a872b0, 0xc156349a782b0, 0xc14365a9872b0, 0xc14365a9782b0, 0xc143659a872b0, 0xc143659a782b0, 0xc14356a9872b0, 0xc14356a9782b0, 0xc143569a872b0, 0xc143569a782b0, 0xc13465a9872b0, 0xc13465a9782b0, 0xc134659a872b0, 0xc134659a782b0, 0xc13456a9872b0, 0xc13456a9782b0, 0xc134569a872b0, 0xc134569a782b0, 0xc1876543a92b0, 0xc18765439a2b0, 0xc1876534a92b0, 0xc18765349a2b0, 0xc1875643a92b0, 0xc18756439a2b0, 0xc1875634a92b0, 0xc18756349a2b0, 0xc1786543a92b0, 0xc17865439a2b0, 0xc1786534a92b0, 0xc17865349a2b0, 0xc1785643a92b0, 0xc17856439a2b0, 0xc1785634a92b0, 0xc17856349a2b0, 0xc1658743a92b0, 0xc16587439a2b0, 0xc1658734a92b0, 0xc16587349a2b0, 0xc1657843a92b0, 0xc16578439a2b0, 0xc1657834a92b0, 0xc16578349a2b0, 0xc1568743a92b0, 0xc15687439a2b0, 0xc1568734a92b0, 0xc15687349a2b0, 0xc1567843a92b0, 0xc15678439a2b0, 0xc1567834a92b0, 0xc15678349a2b0, 0xc1874365a92b0, 0xc18743659a2b0, 0xc1874356a92b0, 0xc18743569a2b0, 0xc1873465a92b0, 0xc18734659a2b0, 0xc1873456a92b0, 0xc18734569a2b0, 0xc1784365a92b0, 0xc17843659a2b0, 0xc1784356a92b0, 0xc17843569a2b0, 0xc1783465a92b0, 0xc17834659a2b0, 0xc1783456a92b0, 0xc17834569a2b0, 0xc1438765a92b0, 0xc14387659a2b0, 0xc1438756a92b0, 0xc14387569a2b0, 0xc1437865a92b0, 0xc14378659a2b0, 0xc1437856a92b0, 0xc14378569a2b0, 0xc1348765a92b0, 0xc13487659a2b0, 0xc1348756a92b0, 0xc13487569a2b0, 0xc1347865a92b0, 0xc13478659a2b0, 0xc1347856a92b0, 0xc13478569a2b0, 0xc1654387a92b0, 0xc16543879a2b0, 0xc1654378a92b0, 0xc16543789a2b0, 0xc1653487a92b0, 0xc16534879a2b0, 0xc1653478a92b0, 0xc16534789a2b0, 0xc1564387a92b0, 0xc15643879a2b0, 0xc1564378a92b0, 0xc15643789a2b0, 0xc1563487a92b0, 0xc15634879a2b0, 0xc1563478a92b0, 0xc15634789a2b0, 0xc1436587a92b0, 0xc14365879a2b0, 0xc1436578a92b0, 0xc14365789a2b0, 0xc1435687a92b0, 0xc14356879a2b0, 0xc1435678a92b0, 0xc14356789a2b0, 0xc1346587a92b0, 0xc13465879a2b0, 0xc1346578a92b0, 0xc13465789a2b0, 0xc1345687a92b0, 0xc13456879a2b0, 0xc1345678a92b0, 0xc13456789a2b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part15_checked : part15.all (fun c => decide (Check c)) = true := by decide +kernel

private def codes : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15

theorem checked : codes.all (fun c => decide (Check c)) = true := by
  simp only [codes,List.all_append,part0_checked,part1_checked,part2_checked,part3_checked,part4_checked,part5_checked,part6_checked,part7_checked,part8_checked,part9_checked,part10_checked,part11_checked,part12_checked,part13_checked,part14_checked,part15_checked,Bool.and_self]

private def preserves (e : Fin 13 ≃ Fin 13) : Prop :=
  e 0 = 0 ∧ petals.image (Finset.image e) = petals ∧ base.image e = base

theorem equivalence (code : Nat) (hc : code ∈ codes) :
    ∃ e : Fin 13 ≃ Fin 13, (e : Fin 13 → Fin 13) = label code ∧ preserves e := by
  obtain ⟨hn,he0,heP,heB⟩ := of_decide_eq_true (List.all_eq_true.mp checked code hc)
  let e := Equiv.ofBijective (label code) (Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp hn))
  exact ⟨e,rfl,he0,heP,heB⟩

theorem preserves_refl : preserves (Equiv.refl (Fin 13)) := by
  refine ⟨rfl,?_,by simp⟩
  have hf : (Finset.image (Equiv.refl (Fin 13)) : Block → Block) = id := by
    funext A
    exact Finset.image_id
  rw [hf,Finset.image_id]

theorem preserves_trans {e f : Fin 13 ≃ Fin 13} (he : preserves e) (hf : preserves f) :
    preserves (e.trans f) := by
  obtain ⟨he0,heP,heB⟩ := he
  obtain ⟨hf0,hfP,hfB⟩ := hf
  have h : (Finset.image (e.trans f) : Block → Block) =
      Finset.image f ∘ Finset.image e := by
    funext A
    change A.image (fun x => f (e x)) = (A.image e).image f
    rw [image_image]
    rfl
  refine ⟨?_,?_,?_⟩
  · change f (e 0) = 0
    rw [he0,hf0]
  · rw [h,← image_image,heP,hfP]
  · rw [h,Function.comp_apply,heB,hfB]

theorem minimal (D : Finset Block) :
    ∃ e : Fin 13 ≃ Fin 13, preserves e ∧
      ∀ q, preserves q → key (D.image (Finset.image e)) ≤
        key ((D.image (Finset.image e)).image (Finset.image q)) := by
  let Good (n : Nat) := ∃ r : Fin 13 ≃ Fin 13, preserves r ∧ key (D.image (Finset.image r)) = n
  have h : ∃ n, Good n := ⟨_,Equiv.refl _,preserves_refl,rfl⟩
  obtain ⟨e,he,hkey⟩ := Nat.find_spec h
  refine ⟨e,he,fun q hq => ?_⟩
  rw [hkey]
  have heq : (D.image (Finset.image e)).image (Finset.image q) = D.image (Finset.image (e.trans q)) := by
    rw [image_image]
    congr 1
    funext A
    change (A.image e).image q = A.image (fun x => q (e x))
    rw [image_image]
    rfl
  rw [heq]
  exact Nat.find_min' h ⟨e.trans q,preserves_trans he hq,rfl⟩

end E19StarInsidePermutations
end
section
/- Explicit 13-colorings of the last nonempty meeting-singleton layouts. -/

namespace E19TwelveExplicit

private def allPairs : List Nat := (List.range 13).flatMap fun i =>
  ((List.range 13).drop (i+1)).map fun j => (1 <<< i) ||| (1 <<< j)

private def completion (L : List Nat) : List Nat :=
  L ++ allPairs.filter fun e => L.all fun b => Nat.land e b != e

private def labels (count pack : Nat) : List Nat :=
  (List.range count).map fun i => (pack >>> (4*i)) % 16

private def separated (xs : List (Nat × Nat)) (color : Nat) (used : Nat) : Bool :=
  match xs with
  | [] => true
  | (b,c) :: rest =>
      if c == color then (Nat.land b used == 0) && separated rest color (Nat.lor b used)
      else separated rest color used

private def verify (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) &&
    (List.range 13).all fun c => separated (E.zip cs) c 0

private theorem separated_lor {a b c : Nat} (h : Nat.land a (Nat.lor b c) = 0) :
    Nat.land a b = 0 ∧ Nat.land a c = 0 := by
  change a &&& (b ||| c) = 0 at h
  have hh (i : Nat) : (a.testBit i && (b.testBit i || c.testBit i)) = false := by
    rw [← Nat.testBit_lor,← Nat.testBit_land,h,Nat.zero_testBit]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    change (a &&& b).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_land,Nat.zero_testBit]
    have hi := hh i
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro i
    change (a &&& c).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_land,Nat.zero_testBit]
    have hi := hh i
    cases h1 : a.testBit i <;> cases h2 : c.testBit i <;> simp_all


private lemma separated_tail (xs : List (Nat × Nat)) (c u : Nat)
    (h : separated xs c u = true) :
    ∀ x ∈ xs, x.2 = c → Nat.land x.1 u = 0 := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    unfold separated at h
    split at h
    next ht =>
      have hx := Bool.and_eq_true_iff.mp h
      intro y hy hcolor
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact beq_iff_eq.mp hx.1
      · have hz := ih _ hx.2 y hy hcolor
        exact (separated_lor hz).2
    next ht =>
      intro y hy hcolor
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact False.elim (ht (beq_iff_eq.mpr hcolor))
      · exact ih _ h y hy hcolor

private lemma separated_pairs (xs : List (Nat × Nat)) (c u : Nat)
    (h : separated xs c u = true) :
    xs.Pairwise (fun x y => x.2 = c → y.2 = c → Nat.land x.1 y.1 = 0) := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    unfold separated at h
    apply List.pairwise_cons.mpr
    split at h
    next ht =>
      have hx := Bool.and_eq_true_iff.mp h
      refine ⟨?_, ih _ hx.2⟩
      intro y hy _ hyc
      have hz := separated_tail xs c (Nat.lor x.1 u) hx.2 y hy hyc
      change x.1 &&& y.1 = 0
      rw [Nat.land_comm]
      exact (separated_lor hz).1
    next ht =>
      exact ⟨fun y hy hxc hyc => False.elim (ht (beq_iff_eq.mpr hxc)),ih _ h⟩

theorem verify_separated (layout : List Nat) (pack : Nat) (h : verify layout pack = true)
    (c : Nat) (hc : c < 13) :
    ((completion layout).zip (labels (completion layout).length pack)).Pairwise
      (fun x y => x.2 = c → y.2 = c → Nat.land x.1 y.1 = 0) := by
  obtain ⟨_, hcheck⟩ := Bool.and_eq_true_iff.mp h
  exact separated_pairs _ _ 0 (List.all_eq_true.mp hcheck c (List.mem_range.mpr hc))


end E19TwelveExplicit
end
section
/- Transport a checked finite coloring to actual blocks. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition E19TwelvePartition E19TwelveExplicit

namespace E19TwelveExplicitTransfer

private theorem encode_inj : Function.Injective encodeBlock := by
  intro A B h
  ext v
  have hh := congrArg (fun a : Nat => a.testBit v.val) h
  rw [point_test,point_test] at hh
  by_cases hv : v ∈ A <;> simp_all

private theorem intersection_nonzero (A B : Block) (h : (A ∩ B).Nonempty) :
    Nat.land (encodeBlock A) (encodeBlock B) ≠ 0 := by
  intro hz
  obtain ⟨v,hv⟩ := h
  obtain ⟨hA,hB⟩ := mem_inter.mp hv
  have ht := congrArg (fun a : Nat => a.testBit v.val) hz
  change ((encodeBlock A) &&& (encodeBlock B)).testBit v.val = _ at ht
  simp [Nat.testBit_land,point_test,hA,hB] at ht

private theorem encode_pair (i j : Fin 13) :
    encodeBlock {i,j} = (1 <<< i.val) ||| (1 <<< j.val) := by
  apply Nat.eq_of_testBit_eq
  intro n
  have he (ps : List (Fin 13)) :
      (encodePoints ps).testBit n = decide (∃ v ∈ ps, v.val = n) := by
    induction ps with
    | nil => simp [encodePoints]
    | cons p ps ih =>
      simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,
        or_and_right,exists_or]
  rw [encodeBlock,he,Nat.testBit_or,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.testBit_two_pow,Nat.testBit_two_pow,← Bool.decide_or]
  apply Bool.decide_congr
  simp only [blockPoints,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]

private theorem mem_allPairs (A : Block) (hA : A.card = 2) : encodeBlock A ∈ allPairs := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hA
  suffices h : ∀ (i j : Fin 13), i < j → encodeBlock {i,j} ∈ allPairs by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact h i j hij
    · rw [pair_comm]
      exact h j i hji
  intro i j hij
  rw [encode_pair]
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨j.val,?_,rfl⟩⟩
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨j.val-(i.val+1),by simp; omega,?_⟩
  rw [List.getElem_range]
  omega

private theorem subset_of_land (A B : Block)
    (h : Nat.land (encodeBlock A) (encodeBlock B) = encodeBlock A) : A ⊆ B := by
  intro v hv
  have ht := congrArg (fun a : Nat => a.testBit v.val) h
  change ((encodeBlock A) &&& (encodeBlock B)).testBit v.val = _ at ht
  simpa [Nat.testBit_land,point_test,hv] using ht

theorem completion_contains (L : Finset Block) (large : List Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlarge : ∀ A ∈ L, 3 ≤ A.card → A ∈ large)
    (hlin : ∀ A ∈ L, ∀ B ∈ large, (A ∩ B).card ≤ 1 ∨ A = B) :
    ∀ A ∈ L, encodeBlock A ∈ completion (large.map encodeBlock) := by
  intro A hA
  apply List.mem_append.mpr
  by_cases ha : A ∈ large
  · exact Or.inl (List.mem_map_of_mem ha)
  · have hcard : A.card = 2 := by
      have hl := hsize A hA
      by_contra hn
      exact ha (hlarge A hA (by omega))
    refine Or.inr (List.mem_filter.mpr ⟨mem_allPairs A hcard,List.all_eq_true.mpr ?_⟩)
    intro n hn
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hn
    apply bne_iff_ne.mpr
    intro hsub
    have he := subset_of_land A B hsub
    rcases hlin A hA B hB with h | rfl
    · rw [inter_eq_left.mpr he,hcard] at h
      omega
    · exact ha hB

set_option maxHeartbeats 1200000 in
theorem transport (L : Finset Block) (layout : List Nat) (pack : Nat)
    (h : verify layout pack = true)
    (hmem : ∀ A ∈ L, encodeBlock A ∈ completion layout) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let E := completion layout
  let C := labels E.length pack
  have hlen : C.length = E.length := by simp [C,labels]
  have hcol : ∀ x ∈ C, x < 13 := by
    intro x hx
    exact Nat.blt_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 x hx)
  let idx (A : ↑L) : Fin E.length :=
    ⟨E.idxOf (encodeBlock A.1),List.idxOf_lt_length_of_mem (hmem A.1 A.2)⟩
  have he (A : ↑L) : E[(idx A).val] = encodeBlock A.1 := by
    exact List.getElem_idxOf (idx A).isLt
  have hidx : Function.Injective idx := by
    intro A B hh
    exact Subtype.ext (encode_inj ((he A).symm.trans (hh ▸ he B)))
  let colors (i : Fin E.length) := C[i.val]'(hlen.symm ▸ i.isLt)
  let c (A : ↑L) : Fin 13 := ⟨colors (idx A),hcol _ (List.getElem_mem _)⟩
  refine ⟨c,?_⟩
  have hzip : (E.zip C).length = E.length := by simp [List.length_zip,hlen]
  have hz (i : Fin E.length) : (E.zip C)[i.val]'(hzip.symm ▸ i.isLt) = (E[i.val],colors i) := by
    simp [List.getElem_zip,colors]
  have hlt (A B : ↑L) (hAB : idx A < idx B) (hABcol : c A = c B) :
      Nat.land (encodeBlock A.1) (encodeBlock B.1) = 0 := by
    have hh := List.pairwise_iff_getElem.mp
      (verify_separated layout pack h (c A).val (c A).isLt)
      (idx A).val (idx B).val (hzip.symm ▸ (idx A).isLt) (hzip.symm ▸ (idx B).isLt) hAB
    change (((E.zip C)[(idx A).val]).2 = (c A).val →
      ((E.zip C)[(idx B).val]).2 = (c A).val →
      Nat.land ((E.zip C)[(idx A).val]).1 ((E.zip C)[(idx B).val]).1 = 0) at hh
    rw [hz (idx A),hz (idx B),he A,he B] at hh
    exact hh rfl (congrArg Fin.val hABcol.symm)
  intro A B hab hint heq
  rcases lt_or_gt_of_ne (fun he => hab (hidx he)) with hx | hx
  · exact intersection_nonzero A.1 B.1 hint (hlt A B hx heq)
  · exact intersection_nonzero B.1 A.1 (by simpa [inter_comm] using hint) (hlt B A hx heq.symm)

end E19TwelveExplicitTransfer
end
section
/- Transfer checked full colorings of relabeled star layouts to the original blocks. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition (Block encodeBlock)

namespace E19StarColorTransport

set_option maxHeartbeats 1500000 in
theorem color (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (large : List Block)
    (hlarge : ∀ B, B ∈ large ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B)
    (pack : Nat) (hcheck : E19TwelveExplicit.verify (large.map encodeBlock) pack = true) :
    ∃ C : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B := by
  let f (A : Block) := A.image e
  let M := L.image f
  have hcard (A : Block) : (f A).card = A.card := card_image_of_injective _ e.injective
  have hm (A : Block) (hA : A ∈ L) : f A ∈ M := mem_image_of_mem f hA
  have hMsize (A : Block) (hA : A ∈ M) : 2 ≤ A.card := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (hcard B).symm ▸ hsize B hB
  have hMlarge (A : Block) (hA : A ∈ M) (hA3 : 3 ≤ A.card) : A ∈ large := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [hcard] at hA3
    exact (hlarge _).mpr ⟨B,hB,hA3,rfl⟩
  have hMlin (A : Block) (hA : A ∈ M) (B : Block) (hB : B ∈ large) :
      (A ∩ B).card ≤ 1 ∨ A = B := by
    obtain ⟨A',hA',rfl⟩ := mem_image.mp hA
    obtain ⟨B',hB',_,rfl⟩ := (hlarge B).mp hB
    by_cases he : A' = B'
    · exact Or.inr (congrArg f he)
    · apply Or.inl
      change (A'.image e ∩ B'.image e).card ≤ 1
      rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
      exact hlin A' hA' B' hB' he
  have hmem := E19TwelveExplicitTransfer.completion_contains M large hMsize hMlarge hMlin
  obtain ⟨c,hc⟩ := E19TwelveExplicitTransfer.transport M (large.map encodeBlock) pack hcheck hmem
  let lift (A : ↑L) : ↑M := ⟨f A.1,hm A.1 A.2⟩
  refine ⟨c ∘ lift,?_⟩
  intro A B hne hI
  apply hc
  · intro h
    apply hne
    apply Subtype.ext
    have hh : A.1.image e = B.1.image e := congrArg Subtype.val h
    exact image_injective e.injective hh
  · change (A.1.image e ∩ B.1.image e).Nonempty
    rw [← image_inter _ _ e.injective]
    exact hI.image _

end E19StarColorTransport
end
section
/- Apply a checked coloring of a canonical inside-star layout to its original blocks. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsideLayouts

private noncomputable def layout (D : Finset Block) : List Block :=
  base :: ((List.finRange 5).filter fun i => i != 0).map petal ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))

theorem mem_layout (D : Finset Block) (A : Block) :
    A ∈ layout D ↔ A ∈ insert base (petals ∪ D) := by
  simp only [layout,petals,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,List.mem_mergeSort,Finset.mem_toList,mem_insert,mem_union,
    mem_image,mem_erase,mem_univ,and_true,bne_iff_ne,or_assoc]

private theorem preserves_symm {e : Fin 13 ≃ Fin 13}
    (he : E19StarInsidePermutations.preserves e) : E19StarInsidePermutations.preserves e.symm := by
  obtain ⟨h0,hP,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply 0)
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hP]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem colorWith (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (freeBound : Nat)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ freeBound)
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card ≤ freeBound →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∀ e : Fin 13 ≃ Fin 13,
        (∀ B, B ∈ layout D ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B) →
        ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S := L3.filter fun A => v ∈ A
  let R := L3 \ S
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hbS : b ∈ S := mem_filter.mpr ⟨hbL3,hvb⟩
  have hSL3 : S ⊆ L3 := filter_subset _ _
  have hSL : S ⊆ L := hSL3.trans (filter_subset _ _)
  have hRL : R ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hS3 (A : Block) (hA : A ∈ S) (hne : A ≠ b) : A.card = 3 ∧ v ∈ A :=
    ⟨(hb3 A (hSL hA) hne).antisymm (mem_filter.mp (hSL3 hA)).2,(mem_filter.mp hA).2⟩
  have hR3 (A : Block) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hA3,hnS⟩ := mem_sdiff.mp hA
    have hne : A ≠ b := fun he => hnS (he ▸ hbS)
    exact ⟨(hb3 A (hRL hA) hne).antisymm (mem_filter.mp hA3).2,
      fun h => hnS (mem_filter.mpr ⟨hA3,h⟩)⟩
  obtain ⟨e0,he00,he0b,he0S⟩ := canonical S v hS5 hS12 b hbS hb4 hvb hS3
    (fun A hA B hB => hlin A (hSL hA) B (hSL hB))
  obtain ⟨q,hq,hmin⟩ := E19StarInsidePermutations.minimal (R.image (Finset.image e0.symm))
  let e := q.symm.trans e0
  obtain ⟨hq0,hqP,hqB⟩ := preserves_symm hq
  have he0 : e 0 = v := by
    change e0 (q.symm 0) = v
    rw [hq0,he00]
  have heSym : (Finset.image e : Block → Block) =
      Finset.image e0 ∘ Finset.image q.symm := by
    funext A
    change A.image (fun a => e0 (q.symm a)) = (A.image q.symm).image e0
    rw [image_image]
    rfl
  have heS : petals.image (Finset.image e) = S.erase b := by
    rw [heSym,← image_image,hqP,he0S]
  have heb : base.image e = b := by rw [heSym,Function.comp_apply,hqB,he0b]
  let norm := (Finset.image e.symm : Block → Block)
  let D := R.image norm
  have heD : D = (R.image (Finset.image e0.symm)).image (Finset.image q) := by
    unfold D
    rw [image_image]
    congr 1
    funext A
    change A.image (fun a => q (e0.symm a)) = (Finset.image q ∘ Finset.image e0.symm) A
    rw [Function.comp_apply,image_image]
    rfl
  let F := (Finset.image e : Block → Block)
  have hinv (A : Block) : F (norm A) = A := by simp [F,norm,image_image]
  have hnormF (A : Block) : norm (F A) = A := by simp [F,norm,image_image]
  have hF : Function.Injective F := image_injective e.injective
  have hnorm : Function.Injective norm := image_injective e.symm.injective
  have hDcard : D.card = n-5 := by
    rw [show D.card = R.card from card_image_of_injective _ hnorm,show R = L3 \ S from rfl,
      card_sdiff_of_subset hSL3,hcard,hS5]
  have hDF : D.image F = R := by
    rw [show D = R.image norm from rfl,image_image]
    have he : F ∘ norm = id := funext hinv
    rw [he,image_id]
  have hDFmem (A : Block) (hA : A ∈ D) : F A ∈ R := hDF ▸ mem_image_of_mem F hA
  have hD3 (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨ha,hnot⟩ := hR3 (F A) (hDFmem A hA)
    have hc : (F A).card = A.card := card_image_of_injective _ e.injective
    exact ⟨hc.symm.trans ha,fun hv => hnot (he0 ▸ mem_image_of_mem e hv)⟩
  have hside (A B : Block) : (A ∩ B).card = (F A ∩ F B).card := by
    change _ = (A.image e ∩ B.image e).card
    rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
  have hDb (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ insert base petals) :
      (A ∩ B).card ≤ 1 := by
    have hBS : F B ∈ S := by
      rcases mem_insert.mp hB with rfl | hB
      · exact show base.image e ∈ S from heb.symm ▸ hbS
      · exact (mem_erase.mp (heS ▸ mem_image_of_mem F hB)).2
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hSL hBS)
      (fun he => (mem_sdiff.mp (hDFmem A hA)).2 (he.symm ▸ hBS))
  have hDD (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ D) (he : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hRL (hDFmem B hB)) (fun h => he (hF h))
  have hwhole : (insert base (petals ∪ D)).image F = L3 := by
    rw [image_insert,image_union,hDF,show F base = b from heb,show petals.image F = S.erase b from heS]
    rw [← insert_union,insert_erase hbS,union_sdiff_of_subset hSL3]
  have hdegree (w : Fin 13) :
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card =
        (L3.filter fun A => e w ∈ A).card := by
    let Z := insert base (petals ∪ D)
    have hw (A : Block) : w ∈ A ↔ e w ∈ F A := by simp [F]
    have he : (Z.filter fun A => w ∈ A).image F = L3.filter (fun A => e w ∈ A) := by
      rw [← hwhole]
      ext B
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨A,⟨hA,hwA⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(hw A).mp hwA⟩
      · rintro ⟨⟨A,hA,rfl⟩,hwA⟩
        exact ⟨A,⟨hA,(hw A).mpr hwA⟩,rfl⟩
    rw [← show ((Z.filter fun A => w ∈ A).image F).card =
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card from card_image_of_injective _ hF,he]
  have hout : e 12 ∉ S.biUnion id := by
    rintro hw
    obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
    by_cases hAb : A = b
    · subst A
      have he : e 12 ∈ base.image e := heb.symm ▸ hwA
      exact (by decide : (12 : Fin 13) ∉ base) (by simpa using he)
    · have hA' : A ∈ petals.image F := heS.symm ▸ mem_erase.mpr ⟨hAb,hA⟩
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      have hb12 : ∀ k : Fin 5, (12 : Fin 13) ∉ petal k := by decide +kernel
      exact hb12 i (by simpa [F] using hwA)
  refine lookup D hDcard hD3 hDb hDD
    (fun w => (hdegree w).trans_le (hmax (e w))) ((hdegree 12).trans_le (hfree (e 12) hout))
    (fun r hr => by simpa only [heD] using hmin r hr) e.symm ?_
  intro A
  rw [mem_layout]
  constructor
  · intro hA
    have hFA : F A ∈ L3 := hwhole ▸ mem_image_of_mem F hA
    exact ⟨F A,(mem_filter.mp hFA).1,(mem_filter.mp hFA).2,hnormF A⟩
  · rintro ⟨B,hB,hB3,rfl⟩
    have hB3' : B ∈ L3 := mem_filter.mpr ⟨hB,hB3⟩
    rw [← hwhole] at hB3'
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB3'
    have he : (F C).image e.symm = C := hnormF C
    rwa [he]

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (freeBound : Nat)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ freeBound)
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card ≤ freeBound →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∃ pack, E19TwelveExplicit.verify ((layout D).map encodeBlock) pack = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax freeBound hfree ?_
  intro D hcardD hD hside hlinD hmaxD hfreeD hmin e he
  obtain ⟨p,hp⟩ := lookup D hcardD hD hside hlinD hmaxD hfreeD hmin
  exact E19StarColorTransport.color L e hsize hlin (layout D) he p hp

end E19StarInsideLayouts
end
section
/- Relabel an outside star and its four-set into one of the three canonical forms. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase

namespace E19StarOutsideNormalForm

set_option maxHeartbeats 1400000 in
theorem normal_form (goodCode : ∀ k : Fin (2^13), Good (decode k.val))
    (S : Finset Block) (v : Fin 13) (h5 : S.card = 5)
    (hu : (S.biUnion id).card = 11)
    (hS : ∀ A ∈ S, A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b.card = 4) (hv : v ∉ b)
    (hlinb : ∀ A ∈ S, (b ∩ A).card ≤ 1) :
    ∃ (e : Fin 13 ≃ Fin 13) (j : Fin 3),
      e 0 = v ∧ star.image (Finset.image e) = S ∧ (base j).image e = b := by
  obtain ⟨e,he0,heS⟩ := label S v h5 hu hS hlin
  have hstar : star.image (Finset.image e) = S := by
    change ((univ : Finset (Fin 5)).image petal).image (Finset.image e) = S
    rw [image_image]
    exact heS.symm
  let B := b.image e.symm
  have hB : B.image e = b := by
    change (b.image e.symm).image e = b
    rw [image_image]
    simp
  have hB4 : B.card = 4 := (card_image_of_injective _ e.symm.injective).trans hb
  have hB0 : 0 ∉ B := by
    intro h
    have hh := mem_image_of_mem e h
    rw [hB,he0] at hh
    exact hv hh
  have hBpetal (i : Fin 5) : (B ∩ petal i).card ≤ 1 := by
    have hA : (petal i).image e ∈ S := by
      rw [← hstar]
      exact mem_image_of_mem _ (mem_image_of_mem petal (mem_univ i))
    have hh := hlinb _ hA
    rw [← hB,← image_inter _ _ e.injective,card_image_of_injective _ e.injective] at hh
    exact hh
  obtain ⟨q,j,hq0,hqS,hqB⟩ := canonical_of_codes goodCode B hB4 hB0 hBpetal
  let f := q.trans e
  have hf : (Finset.image f : Block → Block) = Finset.image e ∘ Finset.image q := by
    funext A
    change A.image (fun v => e (q v)) = (A.image q).image e
    rw [image_image]
    rfl
  refine ⟨f,j,?_,?_,?_⟩
  · change e (q 0) = v
    rw [hq0,he0]
  · rw [hf,← image_image,hqS,hstar]
  · rw [hf,Function.comp_apply,hqB,hB]

end E19StarOutsideNormalForm
end
section
/- Connect colorings of canonical layouts to actual outside stars. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarOutsideLayouts

private noncomputable def layout (j : Fin 3) (D : Finset Block) : List Block :=
  base j :: (List.finRange 5).map petal ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))

theorem mem_layout (j : Fin 3) (D : Finset Block) (B : Block) :
    B ∈ layout j D ↔ B = base j ∨ B ∈ E19StarCanonBase.star ∨ B ∈ D := by
  simp only [layout,List.mem_cons,List.mem_append,List.mem_map,List.mem_mergeSort,Finset.mem_toList,
    List.mem_finRange,true_and,E19StarCanonBase.star,mem_image,mem_univ,or_assoc]

set_option maxHeartbeats 1900000 in
theorem colorWith {n : Nat} (goodCode : ∀ k : Fin (2^13), Good (decode k.val))
    (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hW : 12 ≤ ((L.filter fun A => 3 ≤ A.card).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∉ b)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS11 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 11)
    (lookup : ∀ (j : Fin 3) (D : Finset Block),
      D.card = n-6 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card →
      (∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      (∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) →
      ∀ e : Fin 13 ≃ Fin 13,
        (∀ B, B ∈ layout j D ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B) →
        ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S := L3.filter fun A => v ∈ A
  let R := (L3 \ S).erase b
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hbS : b ∉ S := fun h => hvb (mem_filter.mp h).2
  have hSL3 : S ⊆ L3 := filter_subset _ _
  have hRL3 : R ⊆ L3 := (erase_subset _ _).trans sdiff_subset
  have hSL := hSL3.trans (filter_subset _ _)
  have hRL := hRL3.trans (filter_subset _ _)
  have hS3 (A : Block) (hA : A ∈ S) : A.card = 3 ∧ v ∈ A := by
    have hne : A ≠ b := fun he => hbS (he ▸ hA)
    exact ⟨Nat.le_antisymm (hb3 A (hSL hA) hne) (mem_filter.mp (hSL3 hA)).2,(mem_filter.mp hA).2⟩
  have hR3 (A : Block) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hne,hsub⟩ := mem_erase.mp hA
    obtain ⟨hA3,hAS⟩ := mem_sdiff.mp hsub
    exact ⟨Nat.le_antisymm (hb3 A (hRL hA) hne) (mem_filter.mp hA3).2,
      fun h => hAS (mem_filter.mpr ⟨hA3,h⟩)⟩
  have hRcard : R.card = n-6 := by
    rw [show R = (L3 \ S).erase b from rfl,card_erase_of_mem (mem_sdiff.mpr ⟨hbL3,hbS⟩),
      card_sdiff_of_subset hSL3,hcard,hS5,Nat.sub_sub]
  obtain ⟨e0,j,he00,he0S,he0b⟩ := E19StarOutsideNormalForm.normal_form goodCode S v hS5 hS11 hS3
    (fun A hA B hB => hlin A (hSL hA) B (hSL hB)) b hb4 hvb
    (fun A hA => hlin b hb A (hSL hA) (fun he => hbS (he.symm ▸ hA)))
  obtain ⟨q,hq,hmin⟩ := minimal j (R.image (Finset.image e0.symm))
  let e := q.symm.trans e0
  obtain ⟨hq0,hqS,hqb⟩ := preserves_symm j hq
  have he0 : e 0 = v := by
    change e0 (q.symm 0) = v
    rw [hq0,he00]
  have heSym : (Finset.image e : Block → Block) =
      Finset.image e0 ∘ Finset.image q.symm := by
    funext A
    change A.image (fun a => e0 (q.symm a)) = (A.image q.symm).image e0
    rw [image_image]
    rfl
  have heS : E19StarCanonBase.star.image (Finset.image e) = S := by
    rw [heSym,← image_image,hqS,he0S]
  have heb : (base j).image e = b := by rw [heSym,Function.comp_apply,hqb,he0b]
  let norm (A : Block) := A.image e.symm
  let D := R.image norm
  have heD : D = (R.image (Finset.image e0.symm)).image (Finset.image q) := by
    unfold D
    rw [image_image]
    congr 1
    funext A
    change A.image (fun a => q (e0.symm a)) = (Finset.image q ∘ Finset.image e0.symm) A
    rw [Function.comp_apply,image_image]
    rfl
  have hminD (r : Fin 13 ≃ Fin 13) (hr : preserves j r) :
      key D ≤ key (D.image (Finset.image r)) := by
    rw [heD]
    exact hmin r hr
  have hnorm : Function.Injective norm := image_injective e.symm.injective
  have hcardB (A : Block) : (norm A).card = A.card := card_image_of_injective _ e.symm.injective
  have hnb : norm b = base j := by rw [← heb]; simp [norm,image_image]
  have hpetal (i : Fin 5) : (petal i).image e ∈ S := by
    rw [← heS]
    exact mem_image_of_mem _ (mem_image_of_mem petal (mem_univ i))
  have hNS (A : Block) : norm A ∈ E19StarCanonBase.star ↔ A ∈ S := by
    constructor
    · intro h
      rw [← heS]
      refine mem_image.mpr ⟨norm A,h,?_⟩
      simp [norm,image_image]
    · rw [← heS]
      rintro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      simpa [norm,image_image] using hB
  have hside (A B : Block) : (norm A ∩ norm B).card = (A ∩ B).card := by
    change (A.image e.symm ∩ B.image e.symm).card = _
    rw [← image_inter _ _ e.symm.injective,card_image_of_injective _ e.symm.injective]
  have hDcard : D.card = n-6 := (card_image_of_injective _ hnorm).trans hRcard
  have hD3 (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [hcardB]
    refine ⟨(hR3 B hB).1,?_⟩
    intro hh
    obtain ⟨x,hx,hxe⟩ := mem_image.mp hh
    have he : x = v := by rw [← he0,← hxe,e.apply_symm_apply]
    exact (hR3 B hB).2 (he ▸ hx)
  have hDb (A : Block) (hA : A ∈ D) : (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1 := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    refine ⟨?_,fun i => ?_⟩
    · rw [← hnb,hside]
      exact hlin B (hRL hB) b hb (mem_erase.mp hB).1
    · have he : norm ((petal i).image e) = petal i := by simp [norm,image_image]
      rw [← he,hside]
      exact hlin B (hRL hB) _ (hSL (hpetal i))
        (fun hh => (hR3 B hB).2 (hh.symm ▸ (hS3 _ (hpetal i)).2))
  have hDD (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ D) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨A',hA',rfl⟩ := mem_image.mp hA
    obtain ⟨B',hB',rfl⟩ := mem_image.mp hB
    rw [hside]
    exact hlin A' (hRL hA') B' (hRL hB') (fun h => hne (congrArg norm h))
  have hwhole : insert (base j) (E19StarCanonBase.star ∪ D) = L3.image norm := by
    ext A
    constructor
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact mem_image.mpr ⟨b,hbL3,hnb⟩
      rcases mem_union.mp h with h | h
      · have hA : A.image e ∈ S := heS ▸ mem_image_of_mem (Finset.image e) h
        exact mem_image.mpr ⟨A.image e,hSL3 hA,by simp [norm,image_image]⟩
      · obtain ⟨C,hC,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨C,hRL3 hC,rfl⟩
    · rintro h
      obtain ⟨C,hC,rfl⟩ := mem_image.mp h
      by_cases hCb : C = b
      · exact mem_insert.mpr (Or.inl (hCb ▸ hnb))
      apply mem_insert.mpr
      right
      by_cases hCS : C ∈ S
      · exact mem_union.mpr (Or.inl ((hNS C).mpr hCS))
      · exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_erase.mpr ⟨hCb,mem_sdiff.mpr ⟨hC,hCS⟩⟩)))
  have hbig : 12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card := by
    rw [hwhole]
    have he : (L3.image norm).biUnion id = (L3.biUnion id).image e.symm := by
      ext x
      constructor
      · intro h
        obtain ⟨B,hB,hx⟩ := mem_biUnion.mp h
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨A,hA,hy⟩,rfl⟩
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨norm A,mem_image_of_mem _ hA,mem_image_of_mem _ hyA⟩
    rw [he,card_image_of_injective _ e.symm.injective]
    exact hW
  have hmax' (w : Fin 13) :
      ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5 := by
    have hmemNorm (A : Block) : w ∈ norm A ↔ e w ∈ A := by
      change w ∈ A.image e.symm ↔ e w ∈ A
      constructor
      · intro h
        obtain ⟨x,hx,he⟩ := mem_image.mp h
        have hx' : x = e w := by rw [← he,e.apply_symm_apply]
        exact hx' ▸ hx
      · intro h
        exact mem_image.mpr ⟨e w,h,e.symm_apply_apply w⟩
    rw [hwhole]
    have he : ((L3.image norm).filter fun A => w ∈ A) =
        (L3.filter fun A => e w ∈ A).image norm := by
      ext B
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨A,hA,rfl⟩,hw⟩
        exact ⟨A,⟨hA,(hmemNorm A).mp hw⟩,rfl⟩
      · rintro ⟨A,⟨hA,hw⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(hmemNorm A).mpr hw⟩
    rw [he,card_image_of_injective _ hnorm]
    exact hmax (e w)
  refine lookup j D hDcard hD3 hDb hDD hbig hmax' hminD e.symm ?_
  intro A
  rw [mem_layout,← mem_union,← mem_insert,hwhole,mem_image]
  simp only [L3,mem_filter,norm]
  constructor
  · rintro ⟨B,⟨hB,hB3⟩,rfl⟩
    exact ⟨B,hB,hB3,rfl⟩
  · rintro ⟨B,hB,hB3,rfl⟩
    exact ⟨B,⟨hB,hB3⟩,rfl⟩

theorem color {n : Nat} (goodCode : ∀ k : Fin (2^13), Good (decode k.val))
    (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hW : 12 ≤ ((L.filter fun A => 3 ≤ A.card).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∉ b)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS11 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 11)
    (lookup : ∀ (j : Fin 3) (D : Finset Block),
      D.card = n-6 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card →
      (∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      (∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) →
      ∃ pack, E19TwelveExplicit.verify ((layout j D).map encodeBlock) pack = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine colorWith goodCode L hsize hlin hcard hW hmax b hb hb4 hb3 v hvb hS5 hS11 ?_
  intro j D hDcard hD hDb hDD hbig hmax' hminD e he
  obtain ⟨p,hp⟩ := lookup j D hDcard hD hDb hDD hbig hmax' hminD
  exact E19StarColorTransport.color L e hsize hlin (layout j D) he p hp

end E19StarOutsideLayouts
end
section
/- Enumerate the compatible off-star triples of an eleven-block outside layout. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase
open E19H3Case5BitPartition (encodeBlock compatible compatible_of_linear)

namespace E19StarOutsideEnumeration

private def eligible (j : Fin 3) (mask : Nat) : Bool :=
  let A := decode mask
  Nat.beq A.card 3 && !mask.testBit 0 &&
    compatible mask (encodeBlock (base j)) &&
    (List.finRange 5).all fun i => compatible mask (encodeBlock (petal i))

private def pool (j : Fin 3) : List Nat := (List.range (2^13)).filter (eligible j)

private def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, masks =>
      masks.flatMap fun m =>
        (choose n (masks.filter fun k => Nat.blt m k && compatible m k)).map (m :: ·)

theorem mem_choose (xs masks : List Nat)
    (hm : ∀ x ∈ xs, x ∈ masks)
    (hord : xs.Pairwise (· < ·))
    (hcompat : xs.Pairwise (fun a b => compatible a b = true)) :
    xs ∈ choose xs.length masks := by
  induction xs generalizing masks with
  | nil => simp [choose]
  | cons a xs ih =>
    obtain ⟨hla,hord⟩ := List.pairwise_cons.mp hord
    obtain ⟨hca,hcompat⟩ := List.pairwise_cons.mp hcompat
    refine List.mem_flatMap.mpr ⟨a,hm a (by simp),?_⟩
    exact List.mem_map.mpr ⟨xs,ih _ (fun x hx => List.mem_filter.mpr
      ⟨hm x (List.mem_cons_of_mem _ hx),Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr (hla x hx),hca x hx⟩⟩)
      hord hcompat,rfl⟩

private def start (j : Fin 3) : List Nat :=
  encodeBlock (base j) :: (List.finRange 5).map (encodeBlock ∘ petal)

private def candidatesN (j : Fin 3) (n : Nat) : List (List Nat) := (choose n (pool j)).map (start j ++ ·)

private def candidates (j : Fin 3) : List (List Nat) := candidatesN j 5

theorem completeN (j : Fin 3) (D : Finset Block) (n : Nat)
    (hcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (E19StarOutsideLayouts.layout j D).map encodeBlock ∈ candidatesN j n := by
  let blocks := D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))
  let ms := blocks.map encodeBlock
  have hmem (A : Block) : A ∈ blocks ↔ A ∈ D := by simp [blocks]
  have hlen : ms.length = n := by simp [ms,blocks,hcard]
  have hnd : blocks.Nodup := (nodup_toList D).mergeSort
  have hle : blocks.Pairwise (fun A B => encodeBlock A ≤ encodeBlock B) := by
    have hh := List.pairwise_mergeSort
      (le := fun A B : Block => decide (encodeBlock A ≤ encodeBlock B))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun A B => Bool.or_eq_true_iff.mpr ((le_total (encodeBlock A) (encodeBlock B)).imp
        decide_eq_true decide_eq_true)) D.toList
    simpa only [blocks,decide_eq_true_eq] using hh
  have henc : Function.Injective encodeBlock := fun A B h =>
    (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))
  have hlt : ms.Pairwise (· < ·) := by
    rw [show ms = blocks.map encodeBlock from rfl,List.pairwise_map]
    apply (hnd.and hle).imp
    rintro A B ⟨hne,hle⟩
    exact lt_of_le_of_ne hle (fun he => hne (henc he))
  have hcompatible : ms.Pairwise (fun a b => compatible a b = true) := by
    rw [show ms = blocks.map encodeBlock from rfl,List.pairwise_map]
    exact hnd.imp_of_mem (fun {A B} hA hB hne =>
      compatible_of_linear A B (hlin A (hmem A |>.mp hA) B (hmem B |>.mp hB) hne))
  have hp (m : Nat) (hm : m ∈ ms) : m ∈ pool j := by
    obtain ⟨A,hAm,rfl⟩ := List.mem_map.mp hm
    have hAD := (hmem A).mp hAm
    have h0 := (hD A hAD).2
    have hno : Bool.not ((encodeBlock A).testBit 0) = true := by
      have hn : (0 : Fin 13) ∉ decode (encodeBlock A) := by simpa only [decode_encode] using h0
      simp only [decode,mem_filter,mem_univ,true_and] at hn
      cases hh : (encodeBlock A).testBit 0 with
      | false => rfl
      | true => exact False.elim (hn hh)
    have hc : Nat.beq A.card 3 = true := by rw [(hD A hAD).1]; rfl
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (E19TwelveLayoutKey.mask_bound A),?_⟩
    unfold eligible
    rw [decode_encode]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨hc,hno⟩,compatible_of_linear A (base j) (hbase A hAD).1⟩,
      List.all_eq_true.mpr (fun i _ => compatible_of_linear A (petal i) ((hbase A hAD).2 i))⟩
  have hm := mem_choose ms (pool j) hp hlt hcompatible
  rw [hlen] at hm
  refine List.mem_map.mpr ⟨ms,hm,?_⟩
  simp only [E19StarOutsideLayouts.layout,start,ms,blocks,List.map_cons,List.map_append,List.map_map,List.cons_append]

theorem complete (j : Fin 3) (D : Finset Block)
    (hD5 : D.card = 5)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (E19StarOutsideLayouts.layout j D).map encodeBlock ∈ candidates j :=
  completeN j D 5 hD5 hD hbase hlin

end E19StarOutsideEnumeration
end
section
/- Enumerate compatible off-star triples in the fixed inside-star coordinates. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarInsideLayouts E19StarOutsidePrefixOrder
open E19StarCanonBase (decode decode_encode)
open E19H3Case5BitPartition (encodeBlock compatible compatible_of_linear)

namespace E19StarInsideEnumeration

private def start : List Nat := [2055,25,97,385,1537]

private def eligible (mask : Nat) : Bool :=
  Nat.beq (decode mask).card 3 && !mask.testBit 0 &&
    start.all fun b => compatible mask b

private def pool : List Nat := [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328, 4106, 4108, 4114, 4116, 4130, 4132, 4136, 4144, 4162, 4164, 4168, 4176, 4226, 4228, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem pool_eq : pool = (List.range (2^13)).filter eligible := by
  decide +kernel

private theorem start_eq :
    (base :: ((List.finRange 5).filter fun i => i != 0).map petal).map encodeBlock = start := by
  decide +kernel

private theorem start_geometry (m : Nat) (hm : m ∈ start) :
    ∃ B ∈ insert base petals, m = encodeBlock B := by
  rw [← start_eq] at hm
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
  refine ⟨B,?_ ,rfl⟩
  simpa only [petals,List.mem_cons,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    bne_iff_ne,mem_insert,mem_image,mem_erase,mem_univ,and_true] using hB

private theorem encode_inj : Function.Injective encodeBlock :=
  fun A B h => (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))

theorem layout_eq (D : Finset Block) : (layout D).map encodeBlock = start ++ masks D := by
  let tail := D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))
  have ht : tail.Nodup := (nodup_toList D).mergeSort
  have hs : tail.Pairwise (fun A B => encodeBlock A ≤ encodeBlock B) := by
    have hh := List.pairwise_mergeSort
      (le := fun A B : Block => decide (encodeBlock A ≤ encodeBlock B))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun A B => Bool.or_eq_true_iff.mpr ((le_total (encodeBlock A) (encodeBlock B)).imp
        decide_eq_true decide_eq_true)) D.toList
    simpa only [tail,decide_eq_true_eq] using hh
  have hlt : (tail.map encodeBlock).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact (ht.and hs).imp (fun ⟨hne,hle⟩ => lt_of_le_of_ne hle (fun he => hne (encode_inj he)))
  have htail : tail.map encodeBlock = masks D := by
    apply hlt.eq_of_mem_iff (sortedLT_sort _)
    intro m
    simp only [tail,List.mem_map,List.mem_mergeSort,mem_toList,mem_sort,mem_image]
  change ((base :: ((List.finRange 5).filter fun i => i != 0).map petal) ++ tail).map encodeBlock = _
  rw [List.map_append,start_eq,htail]

theorem mask_geometry (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (∀ m ∈ masks D, m ∈ pool) ∧
    (masks D).Pairwise (· < ·) ∧ (masks D).Pairwise (fun a b => compatible a b = true) := by
  have hmem (m : Nat) : m ∈ masks D ↔ ∃ A ∈ D, encodeBlock A = m := by
    simp only [masks,mem_sort,mem_image]
  refine ⟨?_,(sortedLT_sort _).pairwise,?_⟩
  · intro m hm
    obtain ⟨A,hA,rfl⟩ := (hmem m).mp hm
    have hc : Nat.beq A.card 3 = true := by rw [(hD A hA).1]; rfl
    have h0 := (hD A hA).2
    have hno : Bool.not ((encodeBlock A).testBit 0) = true := by
      have hn : (0 : Fin 13) ∉ decode (encodeBlock A) := by rwa [decode_encode]
      simp only [decode,mem_filter,mem_univ,true_and] at hn
      cases h : (encodeBlock A).testBit 0 with
      | false => rfl
      | true => exact False.elim (hn h)
    rw [pool_eq]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (E19TwelveLayoutKey.mask_bound A),?_⟩
    unfold eligible
    rw [decode_encode]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hc,hno⟩,?_⟩
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨B,hB,rfl⟩ := start_geometry m hm
    exact compatible_of_linear A B (hside A hA B hB)
  · apply (sortedLT_sort (D.image encodeBlock)).pairwise.imp_of_mem
    intro a b ha hb hab
    obtain ⟨A,hA,rfl⟩ := (hmem a).mp ha
    obtain ⟨B,hB,rfl⟩ := (hmem b).mp hb
    exact compatible_of_linear A B (hlin A hA B hB (fun he => hab.ne (congrArg encodeBlock he)))

private def candidates (n : Nat) : List (List Nat) :=
  (E19StarOutsideEnumeration.choose n pool).map (start ++ ·)

theorem complete (D : Finset Block) (n : Nat) (hDcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (layout D).map encodeBlock ∈ candidates n := by
  obtain ⟨hm,hs,hc⟩ := mask_geometry D hD hside hlin
  have hlen : (masks D).length = n := by
    rw [masks,length_sort,card_image_of_injective _ encode_inj,hDcard]
  have hi := E19StarOutsideEnumeration.mem_choose (masks D) pool hm hs hc
  rw [hlen] at hi
  exact List.mem_map.mpr ⟨masks D,hi,(layout_eq D).symm⟩

private def admissible (L : List Nat) : Bool :=
  (List.finRange 13).all fun v => Nat.ble (L.countP fun m => m.testBit v.val) 5

private theorem fixed_nodup :
    (base :: ((List.finRange 5).filter fun i => i != 0).map petal).Nodup := by decide +kernel

private theorem fixed_has_center (A : Block)
    (hA : A ∈ base :: ((List.finRange 5).filter fun i => i != 0).map petal) : 0 ∈ A := by
  rcases List.mem_cons.mp hA with rfl | hA
  · simp [base,petal]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    simp [petal]

theorem layout_nodup (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) :
    (layout D).Nodup := by
  change ((base :: ((List.finRange 5).filter fun i => i != 0).map petal) ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))).Nodup
  refine List.nodup_append.mpr ⟨fixed_nodup,(nodup_toList D).mergeSort,?_⟩
  intro A hA B hB he
  subst B
  exact (hD A (by simpa using hB)).2 (fixed_has_center A hA)

theorem admissible_of_geometry (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hmax : ∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) :
    admissible ((layout D).map encodeBlock) = true := by
  have hset : (layout D).toFinset = insert base (petals ∪ D) := by
    ext A
    exact List.mem_toFinset.trans (mem_layout D A)
  apply List.all_eq_true.mpr
  intro w _
  apply Nat.ble_eq.mpr
  have hb (A : Block) : (encodeBlock A).testBit w.val = decide (w ∈ A) := by
    have he : (w ∈ decode (encodeBlock A)) ↔ w ∈ A := by rw [decode_encode]
    simp only [decode,mem_filter,mem_univ,true_and] at he
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  rw [List.countP_map]
  simp only [Function.comp_def,hb]
  rw [← (layout_nodup D hD).card_eq_countP,hset]
  exact hmax w

end E19StarInsideEnumeration
end
section
/- Search for explicit colorings of finite star layouts and check each result. -/

open E19TwelveExplicit

namespace E19StarGreedyColor

private structure Pending where
  mask : Nat
  index : Nat
  degree : Nat
  blocked : Nat
  saturation : Nat

private def score (trial : Nat) (row : Pending) : Nat :=
  let tie := if trial == 0 then 63-row.index
    else ((((row.index*19349663 + trial*73856093) % 2^32) >>> (trial%9)) % 64)
  4096*row.saturation + 64*row.degree + tie

private def mostConstrained (trial : Nat) (rows : List Pending) : Option Pending :=
  rows.foldl (fun best row =>
    match best with
    | none => some row
    | some before => if score trial before < score trial row then some row else some before) none

private def colorChoice (row : Pending) : Option Nat :=
  (List.range 13).find? (fun c => !row.blocked.testBit c)

private def mark (chosen : Pending) (c : Nat) (rows : List Pending) : List Pending :=
  rows.filterMap fun row =>
    if row.index == chosen.index then none
    else if row.mask &&& chosen.mask != 0 && !(row.blocked.testBit c) then
      some { row with blocked := row.blocked ||| (1 <<< c), saturation := row.saturation+1 }
    else some row

private def fill (trial : Nat) : Nat → List Pending → Nat → Option Nat
  | 0, rows, pack => if rows.isEmpty then some pack else none
  | n+1, rows, pack =>
      match mostConstrained trial rows with
      | none => some pack
      | some chosen =>
          (colorChoice chosen).bind fun c =>
            fill trial n (mark chosen c rows) (pack ||| (c <<< (4*chosen.index)))

private def input (E : List Nat) : List Pending :=
  E.zipIdx.map fun (mask,i) =>
    ⟨mask,i,(E.countP fun other => mask &&& other != 0)-1,0,0⟩

private def choose (layout : List Nat) (rows : List Pending) : List Nat → Option Nat
  | [] => none
  | trial :: rest =>
      match fill trial rows.length rows 0 with
      | none => choose layout rows rest
      | some pack => if verify layout pack then some pack else choose layout rows rest

private def find (layout : List Nat) : Option Nat :=
  choose layout (input (completion layout)) (List.range 12)

theorem choose_verified (layout : List Nat) (rows : List Pending) (trials : List Nat)
    (p : Nat) (h : choose layout rows trials = some p) : verify layout p = true := by
  induction trials with
  | nil => cases h
  | cons trial rest ih =>
    unfold choose at h
    split at h
    · exact ih h
    · split at h
      · obtain rfl := Option.some.inj h
        assumption
      · exact ih h

theorem find_verified (layout : List Nat) (p : Nat) (h : find layout = some p) :
    verify layout p = true :=
  choose_verified layout (input (completion layout)) (List.range 12) p h

end E19StarGreedyColor
end
section
/- Connect the finite coloring search to the outside-star support and degree bounds. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase E19StarOutsideLayouts E19StarOutsideEnumeration
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarOutsideAdmissible

private def admissible (L : List Nat) : Bool :=
  Nat.ble 12 ((L.map decode).toFinset.biUnion id).card &&
    (List.finRange 13).all (fun v => Nat.ble (L.countP fun m => m.testBit v.val) 5)

private theorem fixed_nodup (j : Fin 3) : (base j :: (List.finRange 5).map petal).Nodup := by
  fin_cases j <;> decide +kernel

private theorem fixed_center (j : Fin 3) (A : Block)
    (hA : A ∈ base j :: (List.finRange 5).map petal) : A = base j ∨ 0 ∈ A := by
  rcases List.mem_cons.mp hA with rfl | h
  · exact Or.inl rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr (mem_insert_self _ _)

theorem layout_nodup (j : Fin 3) (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) : (layout j D).Nodup := by
  change ((base j :: (List.finRange 5).map petal) ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))).Nodup
  refine List.nodup_append.mpr ⟨fixed_nodup j,(nodup_toList D).mergeSort,?_⟩
  intro A hA B hB he
  subst B
  have hDA : A ∈ D := by simpa using hB
  rcases fixed_center j A hA with rfl | h
  · have h4 : (base j).card = 4 := by fin_cases j <;> decide
    exact (by decide : ¬ (4 : Nat) = 3) (h4.symm.trans (hD _ hDA).1)
  · exact (hD A hDA).2 h

theorem admissible_of_geometry (j : Fin 3) (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hW : 12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5) :
    admissible ((layout j D).map encodeBlock) = true := by
  let L := layout j D
  let M := insert (base j) (E19StarCanonBase.star ∪ D)
  have hM : L.toFinset = M := by
    ext A
    simp only [L,M,List.mem_toFinset,mem_layout,mem_insert,mem_union]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Nat.ble_eq.mpr
    change 12 ≤ (((L.map encodeBlock).map decode).toFinset.biUnion id).card
    have he : (L.map encodeBlock).map decode = L := by
      simp only [List.map_map,Function.comp_def,decode_encode]
      exact List.map_id L
    rw [he,hM]
    exact hW
  · apply List.all_eq_true.mpr
    intro w _
    apply Nat.ble_eq.mpr
    change (L.map encodeBlock).countP (fun m => m.testBit w.val) ≤ 5
    have htest (A : Block) : (encodeBlock A).testBit w.val = decide (w ∈ A) := by
      have he : (w ∈ decode (encodeBlock A)) ↔ w ∈ A := by rw [decode_encode]
      simp only [decode,mem_filter,mem_univ,true_and] at he
      exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
    rw [List.countP_map]
    simp only [Function.comp_def,htest]
    rw [← (layout_nodup j D hD).card_eq_countP,hM]
    exact hmax w

theorem lookup_from_search
    (done : ∀ j, ((candidates j).filter admissible).all
      (fun L => (E19StarGreedyColor.find L).isSome) = true)
    (j : Fin 3) (D : Finset Block)
    (hD5 : D.card = 5) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hW : 12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5) :
    ∃ pack, E19TwelveExplicit.verify ((layout j D).map encodeBlock) pack = true := by
  let L := (layout j D).map encodeBlock
  have hmem : L ∈ (candidates j).filter admissible := List.mem_filter.mpr
    ⟨complete j D hD5 hD hbase hlin,admissible_of_geometry j D hD hW hmax⟩
  have hc := List.all_eq_true.mp (done j) L hmem
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hc
  exact ⟨p,E19StarGreedyColor.find_verified L p hp⟩

end E19StarOutsideAdmissible
end
section
/- Connect greedy color checks on canonical representatives to an outside star. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder E19StarOutsideLayouts
open E19StarOutsideEnumeration E19StarOutsideAdmissible E19StarOutsidePermutations
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarOutsideCanonSearch

private def canonicalMask (j : Fin 3) (L : List Nat) : Bool :=
  let D := ((L.drop 6).map decode).toFinset
  (codes j).all fun c => Nat.ble (key D) (key (D.image (Finset.image (E19StarOutsidePermutations.label c))))

theorem offBlocks (j : Fin 3) (D : Finset Block) :
    ((((layout j D).map encodeBlock).drop 6).map decode).toFinset = D := by
  let before := base j :: (List.finRange 5).map petal
  let after := D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))
  have hbefore : before.length = 6 := by simp [before]
  have hl : layout j D = before ++ after := rfl
  have ha : ((layout j D).map encodeBlock).drop 6 = after.map encodeBlock := by
    rw [hl,List.map_append]
    exact List.drop_left' (by simpa only [List.length_map] using hbefore)
  rw [ha]
  ext B
  simp only [List.map_map,Function.comp_def,decode_encode,List.mem_toFinset]
  rw [show (fun x : Block => x) = id from rfl,List.map_id]
  simp [after]

theorem canonicalMask_of_minimum (j : Fin 3) (D : Finset Block)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    canonicalMask j ((layout j D).map encodeBlock) = true := by
  unfold canonicalMask
  rw [offBlocks]
  apply List.all_eq_true.mpr
  intro c hc
  exact Nat.ble_eq.mpr (canonical_of_minimal j D hmin c hc)

theorem lookup
    (done : ∀ j, ((candidates j).filter (fun L => admissible L && canonicalMask j L)).all
      (fun L => (E19StarGreedyColor.find L).isSome) = true)
    (j : Fin 3) (D : Finset Block)
    (hD5 : D.card = 5) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hW : 12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    ∃ pack, E19TwelveExplicit.verify ((layout j D).map encodeBlock) pack = true := by
  let L := (layout j D).map encodeBlock
  have hmem : L ∈ (candidates j).filter (fun L => admissible L && canonicalMask j L) :=
    List.mem_filter.mpr ⟨complete j D hD5 hD hbase hlin, Bool.and_eq_true_iff.mpr
      ⟨admissible_of_geometry j D hD hW hmax,canonicalMask_of_minimum j D hmin⟩⟩
  have hcolor := List.all_eq_true.mp (done j) L hmem
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hcolor
  exact ⟨p,E19StarGreedyColor.find_verified L p hp⟩

end E19StarOutsideCanonSearch
end
section
/- Enumerate sorted off-star triples with the prefix symmetry condition. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder
open E19StarOutsideEnumeration E19StarOutsideAdmissible E19StarOutsideCanonSearch
open E19StarOutsidePrefixOrder
open E19H3Case5BitPartition (encodeBlock compatible)

namespace E19StarOutsidePrefixSearch

private def grow (test : List Nat → Bool) : Nat → List Nat → List Nat → List (List Nat)
  | 0, initial, _ => [initial]
  | n+1, initial, pool =>
      pool.flatMap fun x =>
        let next := initial ++ [x]
        if test next then
          grow test n next (pool.filter fun k => Nat.blt x k && compatible x k)
        else []

private theorem choose_pool (n : Nat) (pool xs : List Nat) (h : xs ∈ choose n pool) :
    xs.length = n ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x ∈ pool := by
  induction n generalizing pool xs with
  | zero =>
    simp only [E19StarOutsideEnumeration.choose,List.mem_singleton] at h
    subst xs
    simp
  | succ n ih =>
    obtain ⟨x,hx,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨rest,hrestMem,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlen,hs,hm⟩ := ih _ _ hrestMem
    have hrest (y : Nat) (hy : y ∈ rest) := List.mem_filter.mp (hm y hy)
    refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨?_,hs⟩, ?_⟩
    · intro y hy
      exact Nat.blt_eq.mp ((Bool.and_eq_true_iff.mp (hrest y hy).2).1)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact (hrest y hy).1

theorem grow_complete (test : List Nat → Bool) (n : Nat) (initial pool xs : List Nat)
    (h : xs ∈ choose n pool)
    (hprefix : ∀ k, k ≤ n → test (initial ++ xs.take k) = true) :
    initial ++ xs ∈ grow test n initial pool := by
  induction n generalizing initial pool xs with
  | zero =>
    simp only [E19StarOutsideEnumeration.choose,List.mem_singleton] at h
    subst xs
    simp [grow]
  | succ n ih =>
    obtain ⟨x,hx,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨rest,hrestMem,rfl⟩ := List.mem_map.mp hr
    have hk : test (initial ++ [x]) = true := hprefix 1 (by omega)
    have hc := ih (initial ++ [x]) _ rest hrestMem (by
      intro k hknow
      simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using
        hprefix (k+1) (by omega))
    simp only [grow,List.mem_flatMap]
    exact ⟨x,hx,by
      simpa only [hk,if_true,List.append_assoc,List.singleton_append] using hc⟩

private def prunedN (j : Fin 3) (n : Nat) : List (List Nat) :=
  (grow (E19StarOutsideMaskMap.fastPrefixOK j) n [] (pool j)).map (start j ++ ·)

private def pruned (j : Fin 3) : List (List Nat) := prunedN j 5

theorem complete_prunedN (j : Fin 3) (D : Finset Block) (n : Nat)
    (hDcard : D.card = n) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    (E19StarOutsideLayouts.layout j D).map encodeBlock ∈ prunedN j n := by
  obtain ⟨xs,hxs,hL⟩ := List.mem_map.mp (completeN j D n hDcard hD hbase hlin)
  obtain ⟨hlen,hs,_⟩ := choose_pool _ _ _ hxs
  have hbefore : (start j).length = 6 := by simp [start]
  have hDxs : (xs.map decode).toFinset = D := by
    simpa only [← hL,List.drop_left' hbefore] using offBlocks j D
  have hencode (m : Nat) (hm : m ∈ xs) : encodeBlock (decode m) = m := by
    have hmL := List.mem_append_right (start j) hm
    change m ∈ start j ++ xs at hmL
    rw [hL] at hmL
    obtain ⟨A,_,rfl⟩ := List.mem_map.mp hmL
    rw [decode_encode]
  have hxsD : masks D = xs := by
    apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) hs.sortedLT
    intro m
    rw [mem_sort]
    rw [← hDxs]
    constructor
    · intro hm
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hm
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
      rwa [hencode _ hk]
    · intro hm
      exact mem_image.mpr ⟨decode m,List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨m,hm,rfl⟩),hencode _ hm⟩
  apply List.mem_map.mpr
  refine ⟨xs,?_,hL⟩
  simpa only [List.nil_append] using grow_complete _ n [] (pool j) xs hxs (by
    intro k hk
    rw [E19StarOutsideMaskMap.fastPrefixOK_eq,List.nil_append,← hxsD]
    exact prefixOK_of_minimal j D k (by rwa [hxsD,hlen]) hmin)

theorem lookup_pruned
    (done : ∀ j, ((pruned j).filter admissible).all
      (fun L => (E19StarGreedyColor.find L).isSome) = true)
    (j : Fin 3) (D : Finset Block)
    (hD5 : D.card = 5) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hbase : ∀ A ∈ D, (A ∩ base j).card ≤ 1 ∧ ∀ i, (A ∩ petal i).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hW : 12 ≤ ((insert (base j) (E19StarCanonBase.star ∪ D)).biUnion id).card)
    (hmax : ∀ w : Fin 13, ((insert (base j) (E19StarCanonBase.star ∪ D)).filter fun A => w ∈ A).card ≤ 5)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, preserves j q → key D ≤ key (D.image (Finset.image q))) :
    ∃ pack, E19TwelveExplicit.verify ((E19StarOutsideLayouts.layout j D).map encodeBlock) pack = true := by
  let L := (E19StarOutsideLayouts.layout j D).map encodeBlock
  have hL : L ∈ (pruned j).filter admissible := List.mem_filter.mpr
    ⟨complete_prunedN j D 5 hD5 hD hbase hlin hmin,admissible_of_geometry j D hD hW hmax⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (done j) L hL)
  exact ⟨p,E19StarGreedyColor.find_verified L p hp⟩

end E19StarOutsidePrefixSearch
end
section
/- Prune equivalent prefixes in the normalized inside-star enumeration. -/

open Finset
open E19StarNormalize E19StarInsideCanon E19StarLayoutOrder E19StarInsideLayouts
open E19StarInsideEnumeration E19StarOutsidePrefixOrder E19StarOutsideMaskMap
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsidePrefixSearch

private def prefixOK (xs : List Nat) : Bool :=
  E19StarInsidePermutations.codes.all fun c =>
    Nat.ble (weight xs) (weight ((xs.map (mapMask c)).toFinset.sort (· ≤ ·)))

theorem prefixOK_of_minimal (D : Finset Block) (k : Nat) (hk : k ≤ (masks D).length)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) : prefixOK ((masks D).take k) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨e,he,hpres⟩ := E19StarInsidePermutations.equivalence c hc
  rw [Nat.ble_eq,← image_eq,← he]
  exact prefix_le D k e hk (hmin e hpres)

private def prunedFrom (n : Nat) (allowed : List Nat) : List (List Nat) :=
  (E19StarOutsidePrefixSearch.grow prefixOK n [] allowed).map (start ++ ·)

private def pruned (n : Nat) : List (List Nat) := prunedFrom n pool

theorem complete_prunedFrom (D : Finset Block) (n : Nat) (hcard : D.card = n)
    (allowed : List Nat) (hm : ∀ m ∈ masks D, m ∈ allowed)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) :
    (layout D).map encodeBlock ∈ prunedFrom n allowed := by
  obtain ⟨_,hs,hc⟩ := mask_geometry D hD hside hlin
  have hinj : Function.Injective encodeBlock := fun A B he =>
    (E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode B))
  have hlen : (masks D).length = n := by
    rw [masks,length_sort,card_image_of_injective _ hinj,hcard]
  have hi := E19StarOutsideEnumeration.mem_choose (masks D) allowed hm hs hc
  rw [hlen] at hi
  apply List.mem_map.mpr
  refine ⟨masks D,?_,(layout_eq D).symm⟩
  simpa only [List.nil_append] using
    E19StarOutsidePrefixSearch.grow_complete prefixOK n [] allowed (masks D) hi
      (fun k hk => by
        rw [List.nil_append]
        exact prefixOK_of_minimal D k (hlen.symm ▸ hk) hmin)

theorem complete_pruned (D : Finset Block) (n : Nat) (hcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) :
    (layout D).map encodeBlock ∈ pruned n :=
  complete_prunedFrom D n hcard pool (mask_geometry D hD hside hlin).1 hD hside hlin hmin

end E19StarInsidePrefixSearch
end
section
/- Check all thirteen color supports in one pass through a completed layout. -/

open E19TwelveExplicit

namespace E19StarColorCheck

private def scan : List (Nat × Nat) → List Nat → Bool
  | [], _ => true
  | (b,c) :: rest, occupied =>
      let before := occupied[c]?.getD 0
      Nat.blt c 13 && (b &&& before == 0) &&
        scan rest (occupied.set c (b ||| before))

private theorem scan_separated (xs : List (Nat × Nat)) (occupied : List Nat)
    (hlen : occupied.length = 13) (h : scan xs occupied = true) (c : Nat) :
    separated xs c (occupied[c]?.getD 0) = true := by
  induction xs generalizing occupied with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,i⟩ := x
    have hh : (Nat.blt i 13 && (b &&& occupied[i]?.getD 0 == 0) &&
        scan xs (occupied.set i (b ||| occupied[i]?.getD 0))) = true := h
    obtain ⟨hboth,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hi,hdis⟩ := Bool.and_eq_true_iff.mp hboth
    have hi' : i < occupied.length := hlen.symm ▸ Nat.blt_eq.mp hi
    have hr := ih _ (by simp [hlen]) ht
    by_cases he : i = c
    · subst c
      have hdis' : b &&& occupied[i]?.getD 0 = 0 := beq_iff_eq.mp hdis
      have hr' : separated xs i (b ||| occupied[i]?.getD 0) = true := by
        simpa only [List.getElem?_set_self hi',Option.getD_some] using hr
      simp [separated,hdis',hr']
    · have hr' : separated xs c (occupied[c]?.getD 0) = true := by
        simpa only [List.getElem?_set_ne he] using hr
      simp [separated,he,hr']

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && scan (E.zip cs) (List.replicate 13 0)

theorem valid_sound (layout : List Nat) (pack : Nat) (h : valid layout pack = true) :
    verify layout pack = true := by
  obtain ⟨hcol,hscan⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcol,List.all_eq_true.mpr ?_⟩
  intro c hc
  have hlt := List.mem_range.mp hc
  have hr := scan_separated _ _ (List.length_replicate ..) hscan c
  simpa only [List.getElem?_replicate_of_lt hlt,Option.getD_some] using hr

end E19StarColorCheck
end
section
/- Compute uncovered pairs from one neighbor mask per point. -/

open E19TwelveExplicit

namespace E19StarCompletionFast

private def pair (i j : Nat) : Nat := (1 <<< i) ||| (1 <<< j)

private def neighbors (i : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => if b.testBit i then b ||| neighbors i rest else neighbors i rest

private def completion (L : List Nat) : List Nat :=
  L ++ (List.range 13).flatMap fun i =>
    let row := neighbors i L
    (((List.range 13).drop (i+1)).filter fun j => !row.testBit j).map (pair i)

private theorem pair_bit (i j n : Nat) : (pair i j).testBit n = true ↔ n = i ∨ n = j := by
  simp only [pair,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true_iff,decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

private theorem covered (i j b : Nat) :
    pair i j &&& b = pair i j ↔ b.testBit i = true ∧ b.testBit j = true := by
  constructor
  · intro h
    have hi := congrArg (fun a : Nat => a.testBit i) h
    have hj := congrArg (fun a : Nat => a.testBit j) h
    rw [Nat.testBit_land,(pair_bit i j i).mpr (Or.inl rfl)] at hi
    rw [Nat.testBit_land,(pair_bit i j j).mpr (Or.inr rfl)] at hj
    simpa only [Bool.true_and] using And.intro hi hj
  · rintro ⟨hi,hj⟩
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_land]
    cases h : (pair i j).testBit n with
    | false => rfl
    | true =>
      rcases (pair_bit i j n).mp h with rfl | rfl
      · simp [hi]
      · simp [hj]

private theorem neighbor_uncovered (L : List Nat) (i j : Nat) :
    (L.all fun b => Nat.land (pair i j) b != pair i j) =
      !(neighbors i L).testBit j := by
  change (L.all fun b => pair i j &&& b != pair i j) = !(neighbors i L).testBit j
  induction L with
  | nil => simp [neighbors]
  | cons b L ih =>
    have hb : (pair i j &&& b != pair i j) = !(b.testBit i && b.testBit j) := by
      rw [bne_eq]
      apply congrArg Bool.not
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,Bool.and_eq_true]
      exact covered i j b
    cases hi : b.testBit i <;>
      simp [List.all_cons,hb,hi,ih,neighbors,Nat.testBit_or,Bool.not_or]

theorem completion_eq (L : List Nat) : E19TwelveExplicit.completion L = completion L := by
  unfold E19TwelveExplicit.completion allPairs completion
  rw [List.filter_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro j _
  exact neighbor_uncovered L i j

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && E19StarColorCheck.scan (E.zip cs) (List.replicate 13 0)

theorem valid_eq (layout : List Nat) (pack : Nat) :
    valid layout pack = E19StarColorCheck.valid layout pack := by
  simp only [valid,E19StarColorCheck.valid,completion_eq]

end E19StarCompletionFast
end
section
/- Store the thirteen color supports in disjoint 13-bit fields. -/

open E19TwelveExplicit

namespace E19StarPackedColorCheck

private def slot (state color : Nat) : Nat := (state >>> (13*color)) &&& (2^13-1)

private def add (state color block : Nat) : Nat := state ||| (block <<< (13*color))

private theorem slot_bit (s c i : Nat) :
    (slot s c).testBit i = (s.testBit (13*c+i) && decide (i < 13)) := by
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]

private theorem shifted_bit (block i j n : Nat) (hb : block < 2^13) (hn : n < 13) :
    (block <<< (13*i)).testBit (13*j+n) = (decide (i = j) && block.testBit n) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : 13*i ≤ 13*j+n := by omega
    have hge : 13 ≤ 13*j+n-13*i := by omega
    have hzero := Nat.testBit_eq_false_of_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) hge))
    simp [hij.ne,hle,hzero]
  · have hd : 13*i+n-13*i = n := by omega
    simp [hd]
  · have hlt : 13*j+n < 13*i := by omega
    simp [hji.ne.symm, Nat.not_le_of_lt hlt]

theorem slot_add (s i j b : Nat) (hb : b < 2^13) :
    slot (add s i b) j = if i = j then b ||| slot s j else slot s j := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [slot_bit,add,Nat.testBit_or]
  by_cases hn : n < 13
  · rw [shifted_bit _ _ _ _ hb hn]
    by_cases he : i = j <;> simp [he,hn,slot_bit,Nat.testBit_or,Bool.or_comm]
  · have hzero := Nat.testBit_eq_false_of_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn)))
    by_cases he : i = j <;> simp [he,hn,slot_bit,Nat.testBit_or,hzero]

private def scan : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (b,c) :: rest, state =>
      Nat.blt b 8192 && (b &&& slot state c == 0) && scan rest (add state c b)

private theorem scan_separated (xs : List (Nat × Nat)) (state : Nat) (c : Nat)
    (h : scan xs state = true) : separated xs c (slot state c) = true := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,i⟩ := x
    have hh : (Nat.blt b 8192 && (b &&& slot state i == 0) &&
        scan xs (add state i b)) = true := h
    obtain ⟨hboth,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hb,hdis⟩ := Bool.and_eq_true_iff.mp hboth
    have hb' : b < 2^13 := Nat.blt_eq.mp hb
    have hr := ih _ ht
    rw [slot_add _ _ _ _ hb'] at hr
    by_cases he : i = c
    · subst c
      have hz : b &&& slot state i = 0 := beq_iff_eq.mp hdis
      have hr' : separated xs i (b ||| slot state i) = true := by simpa using hr
      simp [separated,hz,hr']
    · have hr' : separated xs c (slot state c) = true := by simpa only [if_neg he] using hr
      simp [separated,he,hr']

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := E19StarCompletionFast.completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && scan (E.zip cs) 0

theorem valid_sound (layout : List Nat) (pack : Nat) (h : valid layout pack = true) :
    verify layout pack = true := by
  unfold valid at h
  rw [← E19StarCompletionFast.completion_eq] at h
  obtain ⟨hcol,hscan⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcol,List.all_eq_true.mpr ?_⟩
  intro c _
  have hr := scan_separated _ 0 c hscan
  have hz : slot 0 c = 0 := by simp [slot]
  rwa [hz] at hr

end E19StarPackedColorCheck
end
section
/- Complete a large-block coloring using pair sums on the unused pairs. -/

open Finset

namespace E19StarPairAvailability

private abbrev Block := Finset (Fin 13)

private def large (L : Finset Block) : Finset Block := L.filter (fun B => 3 ≤ B.card)

private theorem two_member (A : Block) (hA : A.card = 2) (x : Fin 13) (hx : x ∈ A) :
    ∃ y, x ≠ y ∧ A = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hA
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨b,hab,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨a,hab.symm,by rw [Finset.pair_comm]⟩

theorem extend (L : Finset Block) (label : Fin 13 → ZMod 13)
    (hinj : Function.Injective label)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (color : ↑(large L) → ZMod 13)
    (hproper : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → color A ≠ color B)
    (havailable : ∀ A x, x ∈ A.1 → ∃ y, label x + label y = color A ∧
      (y = x ∨ ∃ D ∈ large L, x ∈ D ∧ y ∈ D)) :
    ∃ C : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B := by
  classical
  let c (A : ↑L) : ZMod 13 :=
    if h : A.1 ∈ large L then color ⟨A.1,h⟩ else ∑ x ∈ A.1, label x
  have hc (A : ↑L) (ha : A.1 ∈ large L) : c A = color ⟨A.1,ha⟩ := dif_pos ha
  have hc2 (A : ↑L) (ha : A.1 ∉ large L) (x : Fin 13) (hx : x ∈ A.1) :
      ∃ y, x ≠ y ∧ A.1 = {x,y} ∧ c A = label x + label y := by
    have hnot : ¬ 3 ≤ A.1.card := fun h => ha (mem_filter.mpr ⟨A.2,h⟩)
    have hcard := hsize A.1 A.2
    obtain ⟨y,hxy,he⟩ := two_member A.1 (by omega) x hx
    refine ⟨y,hxy,he,?_⟩
    change (if h : A.1 ∈ large L then color ⟨A.1,h⟩ else ∑ t ∈ A.1, label t) = _
    rw [dif_neg ha,he,sum_pair hxy]
  have cross (A B : ↑L) (ha : A.1 ∈ large L) (hb : B.1 ∉ large L)
      (x : Fin 13) (hx : x ∈ A.1) (hy : x ∈ B.1) : c A ≠ c B := by
    obtain ⟨y,hxy,hB,hcb⟩ := hc2 B hb x hy
    obtain ⟨z,hz,hcovered⟩ := havailable ⟨A.1,ha⟩ x hx
    intro he
    rw [hc A ha,hcb] at he
    have hzy : z = y := hinj (add_left_cancel (hz.trans he))
    subst z
    rcases hcovered with he | ⟨D,hD,hxD,hyD⟩
    · exact hxy he.symm
    · have hDB : B.1 ≠ D := fun h => hb (h.symm ▸ hD)
      have hi := hlin B.1 B.2 D (mem_filter.mp hD).1 hDB
      have hs : B.1 ⊆ D := by
        rw [hB]
        exact insert_subset hxD (singleton_subset_iff.mpr hyD)
      rw [inter_eq_left.mpr hs,hB,card_pair hxy] at hi
      omega
  refine ⟨fun A => ⟨(c A).val,ZMod.val_lt _⟩,?_⟩
  intro A B hne hI he
  have heq : c A = c B := ZMod.val_injective 13 (congrArg Fin.val he)
  obtain ⟨x,hx⟩ := hI
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  by_cases ha : A.1 ∈ large L
  · by_cases hb : B.1 ∈ large L
    · exact hproper ⟨A.1,ha⟩ ⟨B.1,hb⟩
        (fun h => hne (Subtype.ext (congrArg (fun X : ↑(large L) => X.1) h))) ⟨x,hx⟩
        ((hc A ha).symm.trans (heq.trans (hc B hb)))
    · exact cross A B ha hb x hxA hxB heq
  · by_cases hb : B.1 ∈ large L
    · exact cross B A hb ha x hxB hxA heq.symm
    · obtain ⟨y,_,hA,hcA⟩ := hc2 A ha x hxA
      obtain ⟨z,_,hB,hcB⟩ := hc2 B hb x hxB
      rw [hcA,hcB] at heq
      have hyz := hinj (add_left_cancel heq)
      exact hne (Subtype.ext (hA.trans (hyz ▸ hB.symm)))

end E19StarPairAvailability
end
section
/- Check compact color certificates for the large blocks of a star layout. -/

open Finset
open E19StarPairAvailability
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarPairAvailabilityCert

private def digit (p i : Nat) : Nat := (p >>> (4*i)) % 16

private def permOK (f g : Nat) : Bool :=
  (List.range 13).all fun i =>
    Nat.blt (digit f i) 13 && Nat.blt (digit g i) 13 &&
      (digit g (digit f i) == i) && (digit f (digit g i) == i)

private def partner (f g c i : Nat) : Nat := digit g ((c + 13 - digit f i) % 13)

private def rows (L : List Nat) (pack : Nat) : List (Nat × Nat) :=
  L.zipIdx.map fun (b,i) => (b,digit pack i)

private def agree (A B : Nat × Nat) : Prop :=
  A.1 = B.1 ∨ A.2 ≠ B.2 ∨ A.1 &&& B.1 = 0

private instance : DecidableRel agree := fun x y => by
  unfold agree
  infer_instance

private instance : Std.Symm agree := ⟨fun a b h => by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Nat.land_comm a.1 b.1 ▸ h))⟩

private def available (L : List Nat) (f g : Nat) (R : Nat × Nat) : Bool :=
  Nat.blt R.2 13 && (List.range 13).all fun i =>
    !R.1.testBit i || (partner f g R.2 i == i) ||
      (E19StarCompletionFast.neighbors i L).testBit (partner f g R.2 i)

private def check (L : List Nat) (f g c : Nat) : Bool :=
  permOK f g && decide ((rows L c).Pairwise agree) && (rows L c).all (available L f g)

private theorem perm_parts (f g : Nat) (h : permOK f g = true)
    {i : Nat} (hi : i < 13) :
    digit f i < 13 ∧ digit g i < 13 ∧ digit g (digit f i) = i ∧ digit f (digit g i) = i := by
  have ht := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [Bool.and_eq_true, Nat.blt_eq, and_assoc] using ht

private theorem bit_neighbors (i j : Nat) (L : List Nat) :
    (E19StarCompletionFast.neighbors i L).testBit j = true ↔
      ∃ b ∈ L, b.testBit i = true ∧ b.testBit j = true := by
  induction L with
  | nil => simp [E19StarCompletionFast.neighbors]
  | cons b L ih =>
    cases h : b.testBit i <;>
      simp [E19StarCompletionFast.neighbors, h, Nat.testBit_or, ih, List.mem_cons,
        or_and_right, exists_or]

private theorem rows_first (L : List Nat) (p : Nat) : (rows L p).map Prod.fst = L := by
  simp [rows, List.map_map, Function.comp_def]

private theorem bit_mem (A : Block) (i : Fin 13) : (encodeBlock A).testBit i.val = true ↔ i ∈ A := by
  have h : i ∈ E19StarCanonBase.decode (encodeBlock A) ↔ i ∈ A := by
    rw [E19StarCanonBase.decode_encode]
  simpa only [E19StarCanonBase.decode,mem_filter,mem_univ,true_and] using h

private theorem partner_add (f g c i : Nat) (h : permOK f g = true)
    (hi : i < 13) (hc : c < 13) :
    partner f g c i < 13 ∧
      (digit f i : ZMod 13) + (digit f (partner f g c i) : ZMod 13) = (c : ZMod 13) := by
  let x := (c + 13 - digit f i) % 13
  have hx : x < 13 := Nat.mod_lt _ (by decide)
  obtain ⟨_,hg,_,hf⟩ := perm_parts f g h hx
  refine ⟨hg,?_⟩
  change (digit f i : ZMod 13) + (digit f (digit g x) : ZMod 13) = (c : ZMod 13)
  rw [hf, ← Nat.cast_add]
  apply ZMod.val_injective 13
  simp only [ZMod.val_natCast]
  have hi' := (perm_parts f g h hi).1
  dsimp [x]
  omega

private theorem proper_rows {L : List Nat} {p : Nat} (h : (rows L p).Pairwise agree)
    {a b : Nat × Nat} (ha : a ∈ rows L p) (hb : b ∈ rows L p) (hne : a.1 ≠ b.1)
    (i : Nat) (hi : a.1.testBit i = true) (hj : b.1.testBit i = true) : a.2 ≠ b.2 := by
  rcases h.forall ha hb (fun hEq => hne (congrArg Prod.fst hEq)) with e | e | e
  · exact False.elim (hne e)
  · exact e
  · have ht := congrArg (fun n : Nat => n.testBit i) e
    simp [hi,hj] at ht

theorem sound (L : Finset Block) (B : List Block) (f g c : Nat)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ A' ∈ L, A ≠ A' → (A ∩ A').card ≤ 1)
    (hB : ∀ A, A ∈ B ↔ A ∈ large L)
    (h : check (B.map encodeBlock) f g c = true) :
    ∃ C : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → C A ≠ C A' := by
  classical
  let masks := B.map encodeBlock
  have h' : check masks f g c = true := h
  obtain ⟨hab,hr⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨hf,hpair⟩ := Bool.and_eq_true_iff.mp hab
  have hp := of_decide_eq_true hpair
  have hrow (A : ↑(large L)) : ∃ n, (encodeBlock A.1,n) ∈ rows masks c := by
    have hA : encodeBlock A.1 ∈ masks := List.mem_map.mpr ⟨A.1,(hB _).2 A.2,rfl⟩
    rw [← rows_first masks c] at hA
    obtain ⟨⟨a,n⟩,ha,he⟩ := List.mem_map.mp hA
    exact ⟨n,he ▸ ha⟩
  let color (A : ↑(large L)) : Nat := (hrow A).choose
  have hmem (A : ↑(large L)) : (encodeBlock A.1,color A) ∈ rows masks c := (hrow A).choose_spec
  have havailable' (A : ↑(large L)) :
      available masks f g (encodeBlock A.1,color A) = true := List.all_eq_true.mp hr _ (hmem A)
  have hc (A : ↑(large L)) : color A < 13 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (havailable' A)).1
  have hencode (A A' : Block) (hne : A ≠ A') : encodeBlock A ≠ encodeBlock A' := by
    intro he
    exact hne ((E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode A')))
  refine extend L (fun i => digit f i.val) ?_ hsize hlin (fun A => color A) ?_ ?_
  · intro a b he
    have he' := congrArg ZMod.val he
    simp only [ZMod.val_natCast] at he'
    rw [Nat.mod_eq_of_lt (perm_parts f g hf a.isLt).1,
      Nat.mod_eq_of_lt (perm_parts f g hf b.isLt).1] at he'
    exact Fin.ext ((perm_parts f g hf a.isLt).2.2.1.symm.trans
      ((congrArg (digit g) he').trans (perm_parts f g hf b.isLt).2.2.1))
  · intro A A' hne hI he
    obtain ⟨i,h⟩ := hI
    obtain ⟨hi,hi'⟩ := mem_inter.mp h
    have hb := (bit_mem A.1 i).2 hi
    have hb' := (bit_mem A'.1 i).2 hi'
    have hn : A.1 ≠ A'.1 := fun h => hne (Subtype.ext h)
    change (color A : ZMod 13) = (color A' : ZMod 13) at he
    have hcol := congrArg ZMod.val he
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hc A),Nat.mod_eq_of_lt (hc A')] at hcol
    exact proper_rows hp (hmem A) (hmem A') (hencode _ _ hn) i.val hb hb' hcol
  · intro A x hx
    let j := partner f g (color A) x.val
    obtain ⟨hj,hsum⟩ := partner_add f g (color A) x hf x.isLt (hc A)
    refine ⟨⟨j,hj⟩,hsum,?_⟩
    have hb := (bit_mem A.1 x).2 hx
    have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (havailable' A)).2 x.val
      (List.mem_range.mpr x.isLt)
    simp only [hb,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at ha
    rcases ha with he | he
    · exact Or.inl (Fin.ext he)
    · obtain ⟨b,hb,hi,hj'⟩ := (bit_neighbors x.val j masks).mp he
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hb
      exact Or.inr ⟨D,(hB D).mp hD,(bit_mem D x).1 hi,(bit_mem D ⟨j,hj⟩).1 hj'⟩

theorem transport (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ A' ∈ L, A ≠ A' → (A ∩ A').card ≤ 1)
    (B : List Block)
    (hB : ∀ b, b ∈ B ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = b)
    (f g c : Nat) (h : check (B.map encodeBlock) f g c = true) :
    ∃ C : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → C A ≠ C A' := by
  let M := L.image (Finset.image e)
  have hcard (A : Block) : (A.image e).card = A.card := card_image_of_injective _ e.injective
  have hMsize : ∀ A ∈ M, 2 ≤ A.card := by
    intro A hA
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    simpa only [hcard] using hsize D hD
  have hMlin : ∀ A ∈ M, ∀ A' ∈ M, A ≠ A' → (A ∩ A').card ≤ 1 := by
    intro A hA A' hA' hne
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    obtain ⟨D',hD',rfl⟩ := mem_image.mp hA'
    rw [← image_inter _ _ e.injective, hcard]
    exact hlin D hD D' hD' (fun he => hne (congrArg (Finset.image e) he))
  have hMlarge (b : Block) : b ∈ B ↔ b ∈ large M := by
    rw [hB,large,mem_filter]
    constructor
    · rintro ⟨A,hA,hbig,rfl⟩
      exact ⟨mem_image.mpr ⟨A,hA,rfl⟩,hcard A ▸ hbig⟩
    · rintro ⟨hM,hbig⟩
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hM
      exact ⟨A,hA,by simpa only [hcard] using hbig,rfl⟩
  obtain ⟨C,hC⟩ := sound M B f g c hMsize hMlin hMlarge h
  let E (A : ↑L) : ↑M := ⟨A.1.image e,mem_image.mpr ⟨A.1,A.2,rfl⟩⟩
  refine ⟨C ∘ E,?_⟩
  intro A A' hne hI
  apply hC
  · intro he
    exact hne (Subtype.ext (image_injective e.injective (congrArg Subtype.val he)))
  · change (A.1.image e ∩ A'.1.image e).Nonempty
    rw [← image_inter _ _ e.injective]
    exact hI.image e

end E19StarPairAvailabilityCert
end

section

/- Transfer pair-sum or explicit colorings from the finite inside-star layouts. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsidePairCoverage

private def Good (G : List Nat) : Prop :=
  (∃ p, E19StarPackedColorCheck.valid G p = true) ∨
    ∃ f g c, E19StarPairAvailabilityCert.check G f g c = true

private theorem transport (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (B : List Block) (he : ∀ A, A ∈ B ↔ ∃ D ∈ L, 3 ≤ D.card ∧ D.image e = A)
    (h : Good (B.map encodeBlock)) :
    ∃ c : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → c A ≠ c A' := by
  rcases h with ⟨p,hp⟩ | ⟨f,g,c,hc⟩
  · exact E19StarColorTransport.color L e hsize hlin B he p
      (E19StarPackedColorCheck.valid_sound _ _ hp)
  · exact E19StarPairAvailabilityCert.transport L e hsize hlin B he f g c hc

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible, Good G) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax 5 (fun w _ => hmax w) ?_
  intro D hDcard hD hside hlinD hmaxD _ hmin e he
  have hm := complete_pruned D (n-5) hDcard hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  exact transport L e hsize hlin (layout D) he (covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩))

end E19StarInsidePairCoverage

end

open Finset
open E19StarInsideEnumeration E19StarInsidePrefixSearch E19StarInsidePairCoverage

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private def freeDegree (G : List Nat) : Nat := G.countP (fun m => m.testBit 12)

private def Need (p : Nat → Prop) : Prop :=
  ∀ G ∈ (pruned 8).filter admissible, p (freeDegree G) → Good G

def H1 : Prop := Need (fun d => d = 0)
def H2 : Prop := Need (fun d => d = 1)
def H3 : Prop := Need (fun d => d = 2)
def H4 : Prop := Need (fun d => 3 ≤ d)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v S hstar hmax hv hS hn hpair hcount
  refine E19StarInsidePairCoverage.color L hsize hlin b hb hb4 hb3 v hv 13 hcount hstar hS hmax ?_
  intro G hG
  by_cases hd0 : freeDegree G = 0
  · exact h1 G hG hd0
  by_cases hd1 : freeDegree G = 1
  · exact h2 G hG hd1
  by_cases hd2 : freeDegree G = 2
  · exact h3 G hG hd2
  · exact h4 G hG (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

section

/- A packed coloring of a prefix can reserve colors for blocks appended later. -/

open E19TwelveExplicit (allPairs completion labels verify verify_separated)
open E19StarPackedColorCheck (add scan slot slot_add valid valid_sound)

namespace E19StarPrefixBoundedColor

private def pack : List Nat → Nat
  | [] => 0
  | c :: cs => c + 16 * pack cs

private theorem digit_pack (cs : List Nat) (hc : ∀ c ∈ cs, c < 16)
    (i : Nat) (hi : i < cs.length) : (pack cs >>> (4*i)) % 16 = cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc' := hc c List.mem_cons_self
    cases i with
    | zero => simp [pack, Nat.add_mod, Nat.mod_eq_of_lt hc']
    | succ i =>
      have hi' : i < cs.length := by simpa using hi
      rw [Nat.shiftRight_eq_div_pow, pack, show 4*(i+1) = 4+4*i by omega,
        Nat.pow_add, ← Nat.div_div_eq_div_mul]
      change (((c + 16 * pack cs) / 16) / 2^(4*i)) % 16 = cs[i]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16), Nat.div_eq_of_lt hc', Nat.zero_add]
      simpa only [Nat.shiftRight_eq_div_pow] using
        ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) i hi'

private theorem labels_pack (cs : List Nat) (hc : ∀ c ∈ cs, c < 16) :
    labels cs.length (pack cs) = cs := by
  apply List.ext_getElem (by simp [labels])
  intro i _ hi
  simp only [labels, List.getElem_map, List.getElem_range]
  exact digit_pack cs hc i hi

private theorem zip_projections (rows : List (Nat × Nat)) :
    (rows.map Prod.fst).zip (rows.map Prod.snd) = rows := by
  induction rows with
  | nil => rfl
  | cons a as ih => simp [ih]

private def Apart (a b : Nat × Nat) : Prop := a.2 = b.2 → a.1 &&& b.1 = 0

private theorem scan_of_apart (rows : List (Nat × Nat)) (state : Nat)
    (h : rows.Pairwise Apart) (hsmall : ∀ x ∈ rows, x.1 < 8192)
    (hstate : ∀ x ∈ rows, x.1 &&& slot state x.2 = 0) :
    scan rows state = true := by
  induction rows generalizing state with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨hab,has⟩ := List.pairwise_cons.mp h
    have ha := hsmall a List.mem_cons_self
    have hz := hstate a List.mem_cons_self
    have rest := ih (add state a.2 a.1) has
      (fun b hb => hsmall b (List.mem_cons_of_mem _ hb)) (by
        intro b hb
        have hz' := hstate b (List.mem_cons_of_mem _ hb)
        rw [slot_add _ _ _ _ ha]
        by_cases hcol : a.2 = b.2
        · rw [if_pos hcol, Nat.and_or_distrib_left,
            Nat.and_comm b.1 a.1, hab b hb hcol, hz', Nat.zero_or]
        · rw [if_neg hcol, hz'])
    cases a
    simp only [scan, Nat.blt_eq.mpr ha, hz, beq_self_eq_true, Bool.true_and, rest]

private theorem accept_rows (L : List Nat) (rows : List (Nat × Nat))
    (hmask : rows.map Prod.fst = completion L)
    (hsmall : ∀ x ∈ rows, x.1 < 8192) (hcolor : ∀ x ∈ rows, x.2 < 13)
    (h : rows.Pairwise Apart) : ∃ p, valid L p = true := by
  let cs := rows.map Prod.snd
  have hlen : (completion L).length = cs.length := by rw [← hmask]; simp [cs]
  have hb (c : Nat) (hc : c ∈ cs) : c < 13 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact hcolor x hx
  refine ⟨pack cs,?_⟩
  dsimp only [valid]
  rw [← E19StarCompletionFast.completion_eq, hlen, labels_pack _ (fun c hc => (hb c hc).trans (by decide))]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun c hc => Nat.blt_eq.mpr (hb c hc)),?_⟩
  have hz : (completion L).zip cs = rows := by
    rw [← hmask]
    exact zip_projections rows
  rw [hz]
  exact scan_of_apart rows 0 h hsmall (by intro x hx; simp [slot])

private def checked (k : Nat) (P : List Nat) (p : Nat) : Bool :=
  let E := E19StarCompletionFast.completion P
  let C := labels E.length p
  C.all (fun c => Nat.blt c k) && scan (E.zip C) 0

private theorem checked_rows (k : Nat) (P : List Nat) (p : Nat)
    (hk : k ≤ 13) (h : checked k P p = true) :
    let E := completion P
    let R := E.zip (labels E.length p)
    R.Pairwise Apart ∧ (∀ x ∈ R, x.2 < k) := by
  unfold checked at h
  rw [← E19StarCompletionFast.completion_eq] at h
  let E := completion P
  let C := labels E.length p
  have hl : C.length = E.length := by simp [C, labels]
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
  have hb (x : Nat × Nat) (hx : x ∈ E.zip C) : x.2 < k := by
    have hm := List.mem_map_of_mem (f := Prod.snd) hx
    rw [List.map_snd_zip hl.le] at hm
    exact Nat.blt_eq.mp (List.all_eq_true.mp hc _ hm)
  refine ⟨?_,hb⟩
  have hvalid : valid P p = true := by
    unfold valid
    rw [← E19StarCompletionFast.completion_eq]
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,hs⟩
    intro c hmem
    exact Nat.blt_eq.mpr ((Nat.blt_eq.mp (List.all_eq_true.mp hc _ hmem)).trans_le hk)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij same
  have ca := hb _ (List.getElem_mem hi)
  have hv := verify_separated P p (valid_sound _ _ hvalid) ((E.zip C)[i]).2 (ca.trans_le hk)
  exact (List.pairwise_iff_getElem.mp hv i j hi hj hij) rfl same.symm

private theorem zipIdx_apart (xs : List Nat) (k : Nat) : (xs.zipIdx k).Pairwise Apart := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  simp only [List.getElem_zipIdx] at he
  omega

private def free (L : List Nat) (b : Nat) : Bool := L.all fun A => b &&& A != b

private theorem allPairs_lt (b : Nat) (hb : b ∈ allPairs) : b < 8192 := by
  have h : allPairs.all (fun e => Nat.blt e 8192) = true := by decide +kernel
  exact Nat.blt_eq.mp (List.all_eq_true.mp h _ hb)

set_option maxHeartbeats 2000000 in
theorem extend (k : Nat) (P S : List Nat) (p : Nat) (hk : k + S.length ≤ 13)
    (hP : ∀ b ∈ P, b < 8192) (hS : ∀ b ∈ S, b < 8192)
    (h : checked k P p = true) : ∃ q, valid (P ++ S) q = true := by
  let E := completion P
  let C := labels E.length p
  let R := E.zip C
  let head := R.take P.length
  let kept := (R.drop P.length).filter (fun x => free S x.1)
  let tail := S.zipIdx k
  let rows := (head ++ tail) ++ kept
  obtain ⟨hapart,hcolor⟩ := checked_rows k P p (by omega) h
  have hRmap : R.map Prod.fst = E := by
    apply List.map_fst_zip
    simp [C,labels]
  have hhead : head.map Prod.fst = P := by
    change (R.take P.length).map Prod.fst = P
    rw [List.map_take, hRmap]
    exact List.take_append_length
  have hkept : kept.map Prod.fst = (allPairs.filter (free P)).filter (free S) := by
    change ((R.drop P.length).filter (free S ∘ Prod.fst)).map Prod.fst = _
    rw [← List.filter_map, List.map_drop, hRmap]
    rw [show E = P ++ allPairs.filter (free P) from rfl, List.drop_append_length]
  have helems : (allPairs.filter (free P)).filter (free S) =
      allPairs.filter (free (P ++ S)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [free,List.all_append,Bool.and_comm]
  have hfst : rows.map Prod.fst = completion (P ++ S) := by
    simp only [rows,List.map_append,hhead,tail,List.zipIdx_map_fst,hkept,helems,completion]
    rfl
  have hkeptSub' : List.Sublist kept (R.drop P.length) := List.filter_sublist
  have hsub : List.Sublist (head ++ kept) R := by
    simpa only [head,List.take_append_drop] using hkeptSub'.append_left (R.take P.length)
  have hp := List.pairwise_append.mp (hapart.sublist hsub)
  have hheadSub : head ⊆ R := (List.take_sublist _ _).subset
  have hkeptSub : kept ⊆ R := fun _ hx => (List.drop_sublist _ _).subset (hkeptSub'.subset hx)
  have hcross (x y : Nat × Nat) (hx : x ∈ R) (hy : y ∈ tail) : x.2 ≠ y.2 := by
    have hlow := hcolor _ hx
    have hh := List.le_snd_of_mem_zipIdx hy
    omega
  have hall : rows.Pairwise Apart := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨hp.1,zipIdx_apart S k,?_⟩,hp.2.1,?_⟩
    · intro x hx y hy he
      exact (hcross x y (hheadSub hx) hy he).elim
    · intro x hx y hy he
      rcases List.mem_append.mp hx with hx | hx
      · exact hp.2.2 x hx y hy he
      · exact (hcross y x (hkeptSub hy) hx he.symm).elim
  apply accept_rows _ rows hfst _ _ hall
  · intro x hx
    have hm := List.mem_map_of_mem (f := Prod.fst) hx
    rw [hfst] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hP _ hm
      · exact hS _ hm
    · exact allPairs_lt _ (List.mem_of_mem_filter hm)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (hcolor _ (hheadSub hx)).trans_le (by omega)
      · exact (List.snd_lt_add_of_mem_zipIdx hx).trans_le hk
    · exact (hcolor _ (hkeptSub hx)).trans_le (by omega)

end E19StarPrefixBoundedColor
end

namespace E19StarZeroBridge13

namespace E19H3SmallTables
private def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

end E19H3SmallTables

namespace E19H3SmallCases
open E19H3SmallTables
lemma zipAll_exists {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β)
    (h : zipAll f as bs = true) {a : α} (ha : a ∈ as) : ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => cases ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [zipAll] at h
    | cons y ys =>
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨y, h.1⟩
      · exact ih ys h.2 hmem

end E19H3SmallCases

section
/- Turn checked colorings of the pruned inside-star enumeration into a coloring. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsideCoverage

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible,
      ∃ p, E19StarPackedColorCheck.valid G p = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine E19StarInsideLayouts.color L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax 5
    (fun w _ => hmax w) ?_
  intro D hcardD hD hside hlinD hmaxD _ hmin
  have hm := complete_pruned D (n-5) hcardD hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  obtain ⟨p,hp⟩ := covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩)
  exact ⟨p,E19StarPackedColorCheck.valid_sound _ _ hp⟩

end E19StarInsideCoverage
end

section
/- Index checked inside-star symmetries by packed codes. -/

namespace E19StarInsideCodeIndex

private def packed : Lean.RArray Nat :=
  (.branch 72 (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf 0xcb87a96543210cb9a785634210cb9a785643210cb9a786534210cb9a786543210cb9a875634210cb9a875643210cb9a876534210cb9a876543210cba9785634210cba9785643210cba9786534210cba9786543210cba9875634210cba9875643210cba9876534210) (.leaf 0xcba9658743210cb789a5634210cb789a5643210cb789a6534210cb789a6543210cb78a95634210cb78a95643210cb78a96534210cb78a96543210cb879a5634210cb879a5643210cb879a6534210cb879a6543210cb87a95634210cb87a95643210cb87a96534210)) (.branch 3 (.leaf 0xcb65a98743210cb9a567834210cb9a567843210cb9a568734210cb9a568743210cb9a657834210cb9a657843210cb9a658734210cb9a658743210cba9567834210cba9567843210cba9568734210cba9568743210cba9657834210cba9657843210cba9658734210) (.leaf 0xcb8765a943210cb569a7834210cb569a7843210cb569a8734210cb569a8743210cb56a97834210cb56a97843210cb56a98734210cb56a98743210cb659a7834210cb659a7843210cb659a8734210cb659a8743210cb65a97834210cb65a97843210cb65a98734210))) (.branch 6 (.branch 5 (.leaf 0xcb6587a943210cb78569a34210cb78569a43210cb7856a934210cb7856a943210cb78659a34210cb78659a43210cb7865a934210cb7865a943210cb87569a34210cb87569a43210cb8756a934210cb8756a943210cb87659a34210cb87659a43210cb8765a934210) (.leaf 0xcba9874365210cb56789a34210cb56789a43210cb5678a934210cb5678a943210cb56879a34210cb56879a43210cb5687a934210cb5687a943210cb65789a34210cb65789a43210cb6578a934210cb6578a943210cb65879a34210cb65879a43210cb6587a934210)) (.branch 7 (.leaf 0xcb87a94365210cb9a783456210cb9a783465210cb9a784356210cb9a784365210cb9a873456210cb9a873465210cb9a874356210cb9a874365210cba9783456210cba9783465210cba9784356210cba9784365210cba9873456210cba9873465210cba9874356210) (.branch 8 (.leaf 0xcba9438765210cb789a3456210cb789a3465210cb789a4356210cb789a4365210cb78a93456210cb78a93465210cb78a94356210cb78a94365210cb879a3456210cb879a3465210cb879a4356210cb879a4365210cb87a93456210cb87a93465210cb87a94356210) (.leaf 0xcb43a98765210cb9a347856210cb9a347865210cb9a348756210cb9a348765210cb9a437856210cb9a437865210cb9a438756210cb9a438765210cba9347856210cba9347865210cba9348756210cba9348765210cba9437856210cba9437865210cba9438756210))))) (.branch 13 (.branch 11 (.branch 10 (.leaf 0xcb8743a965210cb349a7856210cb349a7865210cb349a8756210cb349a8765210cb34a97856210cb34a97865210cb34a98756210cb34a98765210cb439a7856210cb439a7865210cb439a8756210cb439a8765210cb43a97856210cb43a97865210cb43a98756210) (.leaf 0xcb4387a965210cb78349a56210cb78349a65210cb7834a956210cb7834a965210cb78439a56210cb78439a65210cb7843a956210cb7843a965210cb87349a56210cb87349a65210cb8734a956210cb8734a965210cb87439a56210cb87439a65210cb8743a956210)) (.branch 12 (.leaf 0xcba9654387210cb34789a56210cb34789a65210cb3478a956210cb3478a965210cb34879a56210cb34879a65210cb3487a956210cb3487a965210cb43789a56210cb43789a65210cb4378a956210cb4378a965210cb43879a56210cb43879a65210cb4387a956210) (.leaf 0xcb65a94387210cb9a563478210cb9a563487210cb9a564378210cb9a564387210cb9a653478210cb9a653487210cb9a654378210cb9a654387210cba9563478210cba9563487210cba9564378210cba9564387210cba9653478210cba9653487210cba9654378210))) (.branch 15 (.branch 14 (.leaf 0xcba9436587210cb569a3478210cb569a3487210cb569a4378210cb569a4387210cb56a93478210cb56a93487210cb56a94378210cb56a94387210cb659a3478210cb659a3487210cb659a4378210cb659a4387210cb65a93478210cb65a93487210cb65a94378210) (.leaf 0xcb43a96587210cb9a345678210cb9a345687210cb9a346578210cb9a346587210cb9a435678210cb9a435687210cb9a436578210cb9a436587210cba9345678210cba9345687210cba9346578210cba9346587210cba9435678210cba9435687210cba9436578210)) (.branch 16 (.leaf 0xcb6543a987210cb349a5678210cb349a5687210cb349a6578210cb349a6587210cb34a95678210cb34a95687210cb34a96578210cb34a96587210cb439a5678210cb439a5687210cb439a6578210cb439a6587210cb43a95678210cb43a95687210cb43a96578210) (.branch 17 (.leaf 0xcb4365a987210cb56349a78210cb56349a87210cb5634a978210cb5634a987210cb56439a78210cb56439a87210cb5643a978210cb5643a987210cb65349a78210cb65349a87210cb6534a978210cb6534a987210cb65439a78210cb65439a87210cb6543a978210) (.leaf 0xcb876543a9210cb34569a78210cb34569a87210cb3456a978210cb3456a987210cb34659a78210cb34659a87210cb3465a978210cb3465a987210cb43569a78210cb43569a87210cb4356a978210cb4356a987210cb43659a78210cb43659a87210cb4365a978210)))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf 0xcb658743a9210cb7856349a210cb785634a9210cb7856439a210cb785643a9210cb7865349a210cb786534a9210cb7865439a210cb786543a9210cb8756349a210cb875634a9210cb8756439a210cb875643a9210cb8765349a210cb876534a9210cb8765439a210) (.leaf 0xcb874365a9210cb5678349a210cb567834a9210cb5678439a210cb567843a9210cb5687349a210cb568734a9210cb5687439a210cb568743a9210cb6578349a210cb657834a9210cb6578439a210cb657843a9210cb6587349a210cb658734a9210cb6587439a210)) (.branch 21 (.leaf 0xcb438765a9210cb7834569a210cb783456a9210cb7834659a210cb783465a9210cb7843569a210cb784356a9210cb7843659a210cb784365a9210cb8734569a210cb873456a9210cb8734659a210cb873465a9210cb8743569a210cb874356a9210cb8743659a210) (.leaf 0xcb654387a9210cb3478569a210cb347856a9210cb3478659a210cb347865a9210cb3487569a210cb348756a9210cb3487659a210cb348765a9210cb4378569a210cb437856a9210cb4378659a210cb437865a9210cb4387569a210cb438756a9210cb4387659a210))) (.branch 24 (.branch 23 (.leaf 0xcb436587a9210cb5634789a210cb563478a9210cb5634879a210cb563487a9210cb5643789a210cb564378a9210cb5643879a210cb564387a9210cb6534789a210cb653478a9210cb6534879a210cb653487a9210cb6543789a210cb654378a9210cb6543879a210) (.leaf 0xc2a9876543b10cb3456789a210cb345678a9210cb3456879a210cb345687a9210cb3465789a210cb346578a9210cb3465879a210cb346587a9210cb4356789a210cb435678a9210cb4356879a210cb435687a9210cb4365789a210cb436578a9210cb4365879a210)) (.branch 25 (.leaf 0xc287a96543b10c29a785634b10c29a785643b10c29a786534b10c29a786543b10c29a875634b10c29a875643b10c29a876534b10c29a876543b10c2a9785634b10c2a9785643b10c2a9786534b10c2a9786543b10c2a9875634b10c2a9875643b10c2a9876534b10) (.branch 26 (.leaf 0xc2a9658743b10c2789a5634b10c2789a5643b10c2789a6534b10c2789a6543b10c278a95634b10c278a95643b10c278a96534b10c278a96543b10c2879a5634b10c2879a5643b10c2879a6534b10c2879a6543b10c287a95634b10c287a95643b10c287a96534b10) (.leaf 0xc265a98743b10c29a567834b10c29a567843b10c29a568734b10c29a568743b10c29a657834b10c29a657843b10c29a658734b10c29a658743b10c2a9567834b10c2a9567843b10c2a9568734b10c2a9568743b10c2a9657834b10c2a9657843b10c2a9658734b10))))) (.branch 31 (.branch 29 (.branch 28 (.leaf 0xc28765a943b10c2569a7834b10c2569a7843b10c2569a8734b10c2569a8743b10c256a97834b10c256a97843b10c256a98734b10c256a98743b10c2659a7834b10c2659a7843b10c2659a8734b10c2659a8743b10c265a97834b10c265a97843b10c265a98734b10) (.leaf 0xc26587a943b10c278569a34b10c278569a43b10c27856a934b10c27856a943b10c278659a34b10c278659a43b10c27865a934b10c27865a943b10c287569a34b10c287569a43b10c28756a934b10c28756a943b10c287659a34b10c287659a43b10c28765a934b10)) (.branch 30 (.leaf 0xc2a9874365b10c256789a34b10c256789a43b10c25678a934b10c25678a943b10c256879a34b10c256879a43b10c25687a934b10c25687a943b10c265789a34b10c265789a43b10c26578a934b10c26578a943b10c265879a34b10c265879a43b10c26587a934b10) (.leaf 0xc287a94365b10c29a783456b10c29a783465b10c29a784356b10c29a784365b10c29a873456b10c29a873465b10c29a874356b10c29a874365b10c2a9783456b10c2a9783465b10c2a9784356b10c2a9784365b10c2a9873456b10c2a9873465b10c2a9874356b10))) (.branch 33 (.branch 32 (.leaf 0xc2a9438765b10c2789a3456b10c2789a3465b10c2789a4356b10c2789a4365b10c278a93456b10c278a93465b10c278a94356b10c278a94365b10c2879a3456b10c2879a3465b10c2879a4356b10c2879a4365b10c287a93456b10c287a93465b10c287a94356b10) (.leaf 0xc243a98765b10c29a347856b10c29a347865b10c29a348756b10c29a348765b10c29a437856b10c29a437865b10c29a438756b10c29a438765b10c2a9347856b10c2a9347865b10c2a9348756b10c2a9348765b10c2a9437856b10c2a9437865b10c2a9438756b10)) (.branch 34 (.leaf 0xc28743a965b10c2349a7856b10c2349a7865b10c2349a8756b10c2349a8765b10c234a97856b10c234a97865b10c234a98756b10c234a98765b10c2439a7856b10c2439a7865b10c2439a8756b10c2439a8765b10c243a97856b10c243a97865b10c243a98756b10) (.branch 35 (.leaf 0xc24387a965b10c278349a56b10c278349a65b10c27834a956b10c27834a965b10c278439a56b10c278439a65b10c27843a956b10c27843a965b10c287349a56b10c287349a65b10c28734a956b10c28734a965b10c287439a56b10c287439a65b10c28743a956b10) (.leaf 0xc2a9654387b10c234789a56b10c234789a65b10c23478a956b10c23478a965b10c234879a56b10c234879a65b10c23487a956b10c23487a965b10c243789a56b10c243789a65b10c24378a956b10c24378a965b10c243879a56b10c243879a65b10c24387a956b10))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf 0xc265a94387b10c29a563478b10c29a563487b10c29a564378b10c29a564387b10c29a653478b10c29a653487b10c29a654378b10c29a654387b10c2a9563478b10c2a9563487b10c2a9564378b10c2a9564387b10c2a9653478b10c2a9653487b10c2a9654378b10) (.leaf 0xc2a9436587b10c2569a3478b10c2569a3487b10c2569a4378b10c2569a4387b10c256a93478b10c256a93487b10c256a94378b10c256a94387b10c2659a3478b10c2659a3487b10c2659a4378b10c2659a4387b10c265a93478b10c265a93487b10c265a94378b10)) (.branch 39 (.leaf 0xc243a96587b10c29a345678b10c29a345687b10c29a346578b10c29a346587b10c29a435678b10c29a435687b10c29a436578b10c29a436587b10c2a9345678b10c2a9345687b10c2a9346578b10c2a9346587b10c2a9435678b10c2a9435687b10c2a9436578b10) (.leaf 0xc26543a987b10c2349a5678b10c2349a5687b10c2349a6578b10c2349a6587b10c234a95678b10c234a95687b10c234a96578b10c234a96587b10c2439a5678b10c2439a5687b10c2439a6578b10c2439a6587b10c243a95678b10c243a95687b10c243a96578b10))) (.branch 42 (.branch 41 (.leaf 0xc24365a987b10c256349a78b10c256349a87b10c25634a978b10c25634a987b10c256439a78b10c256439a87b10c25643a978b10c25643a987b10c265349a78b10c265349a87b10c26534a978b10c26534a987b10c265439a78b10c265439a87b10c26543a978b10) (.leaf 0xc2876543a9b10c234569a78b10c234569a87b10c23456a978b10c23456a987b10c234659a78b10c234659a87b10c23465a978b10c23465a987b10c243569a78b10c243569a87b10c24356a978b10c24356a987b10c243659a78b10c243659a87b10c24365a978b10)) (.branch 43 (.leaf 0xc2658743a9b10c27856349ab10c2785634a9b10c27856439ab10c2785643a9b10c27865349ab10c2786534a9b10c27865439ab10c2786543a9b10c28756349ab10c2875634a9b10c28756439ab10c2875643a9b10c28765349ab10c2876534a9b10c28765439ab10) (.branch 44 (.leaf 0xc2874365a9b10c25678349ab10c2567834a9b10c25678439ab10c2567843a9b10c25687349ab10c2568734a9b10c25687439ab10c2568743a9b10c26578349ab10c2657834a9b10c26578439ab10c2657843a9b10c26587349ab10c2658734a9b10c26587439ab10) (.leaf 0xc2438765a9b10c27834569ab10c2783456a9b10c27834659ab10c2783465a9b10c27843569ab10c2784356a9b10c27843659ab10c2784365a9b10c28734569ab10c2873456a9b10c28734659ab10c2873465a9b10c28743569ab10c2874356a9b10c28743659ab10))))) (.branch 49 (.branch 47 (.branch 46 (.leaf 0xc2654387a9b10c23478569ab10c2347856a9b10c23478659ab10c2347865a9b10c23487569ab10c2348756a9b10c23487659ab10c2348765a9b10c24378569ab10c2437856a9b10c24378659ab10c2437865a9b10c24387569ab10c2438756a9b10c24387659ab10) (.leaf 0xc2436587a9b10c25634789ab10c2563478a9b10c25634879ab10c2563487a9b10c25643789ab10c2564378a9b10c25643879ab10c2564387a9b10c26534789ab10c2653478a9b10c26534879ab10c2653487a9b10c26543789ab10c2654378a9b10c26543879ab10)) (.branch 48 (.leaf 0xcba9876543120c23456789ab10c2345678a9b10c23456879ab10c2345687a9b10c23465789ab10c2346578a9b10c23465879ab10c2346587a9b10c24356789ab10c2435678a9b10c24356879ab10c2435687a9b10c24365789ab10c2436578a9b10c24365879ab10) (.leaf 0xcb87a96543120cb9a785634120cb9a785643120cb9a786534120cb9a786543120cb9a875634120cb9a875643120cb9a876534120cb9a876543120cba9785634120cba9785643120cba9786534120cba9786543120cba9875634120cba9875643120cba9876534120))) (.branch 51 (.branch 50 (.leaf 0xcba9658743120cb789a5634120cb789a5643120cb789a6534120cb789a6543120cb78a95634120cb78a95643120cb78a96534120cb78a96543120cb879a5634120cb879a5643120cb879a6534120cb879a6543120cb87a95634120cb87a95643120cb87a96534120) (.leaf 0xcb65a98743120cb9a567834120cb9a567843120cb9a568734120cb9a568743120cb9a657834120cb9a657843120cb9a658734120cb9a658743120cba9567834120cba9567843120cba9568734120cba9568743120cba9657834120cba9657843120cba9658734120)) (.branch 52 (.leaf 0xcb8765a943120cb569a7834120cb569a7843120cb569a8734120cb569a8743120cb56a97834120cb56a97843120cb56a98734120cb56a98743120cb659a7834120cb659a7843120cb659a8734120cb659a8743120cb65a97834120cb65a97843120cb65a98734120) (.branch 53 (.leaf 0xcb6587a943120cb78569a34120cb78569a43120cb7856a934120cb7856a943120cb78659a34120cb78659a43120cb7865a934120cb7865a943120cb87569a34120cb87569a43120cb8756a934120cb8756a943120cb87659a34120cb87659a43120cb8765a934120) (.leaf 0xcba9874365120cb56789a34120cb56789a43120cb5678a934120cb5678a943120cb56879a34120cb56879a43120cb5687a934120cb5687a943120cb65789a34120cb65789a43120cb6578a934120cb6578a943120cb65879a34120cb65879a43120cb6587a934120)))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf 0xcb87a94365120cb9a783456120cb9a783465120cb9a784356120cb9a784365120cb9a873456120cb9a873465120cb9a874356120cb9a874365120cba9783456120cba9783465120cba9784356120cba9784365120cba9873456120cba9873465120cba9874356120) (.leaf 0xcba9438765120cb789a3456120cb789a3465120cb789a4356120cb789a4365120cb78a93456120cb78a93465120cb78a94356120cb78a94365120cb879a3456120cb879a3465120cb879a4356120cb879a4365120cb87a93456120cb87a93465120cb87a94356120)) (.branch 57 (.leaf 0xcb43a98765120cb9a347856120cb9a347865120cb9a348756120cb9a348765120cb9a437856120cb9a437865120cb9a438756120cb9a438765120cba9347856120cba9347865120cba9348756120cba9348765120cba9437856120cba9437865120cba9438756120) (.leaf 0xcb8743a965120cb349a7856120cb349a7865120cb349a8756120cb349a8765120cb34a97856120cb34a97865120cb34a98756120cb34a98765120cb439a7856120cb439a7865120cb439a8756120cb439a8765120cb43a97856120cb43a97865120cb43a98756120))) (.branch 60 (.branch 59 (.leaf 0xcb4387a965120cb78349a56120cb78349a65120cb7834a956120cb7834a965120cb78439a56120cb78439a65120cb7843a956120cb7843a965120cb87349a56120cb87349a65120cb8734a956120cb8734a965120cb87439a56120cb87439a65120cb8743a956120) (.leaf 0xcba9654387120cb34789a56120cb34789a65120cb3478a956120cb3478a965120cb34879a56120cb34879a65120cb3487a956120cb3487a965120cb43789a56120cb43789a65120cb4378a956120cb4378a965120cb43879a56120cb43879a65120cb4387a956120)) (.branch 61 (.leaf 0xcb65a94387120cb9a563478120cb9a563487120cb9a564378120cb9a564387120cb9a653478120cb9a653487120cb9a654378120cb9a654387120cba9563478120cba9563487120cba9564378120cba9564387120cba9653478120cba9653487120cba9654378120) (.branch 62 (.leaf 0xcba9436587120cb569a3478120cb569a3487120cb569a4378120cb569a4387120cb56a93478120cb56a93487120cb56a94378120cb56a94387120cb659a3478120cb659a3487120cb659a4378120cb659a4387120cb65a93478120cb65a93487120cb65a94378120) (.leaf 0xcb43a96587120cb9a345678120cb9a345687120cb9a346578120cb9a346587120cb9a435678120cb9a435687120cb9a436578120cb9a436587120cba9345678120cba9345687120cba9346578120cba9346587120cba9435678120cba9435687120cba9436578120))))) (.branch 67 (.branch 65 (.branch 64 (.leaf 0xcb6543a987120cb349a5678120cb349a5687120cb349a6578120cb349a6587120cb34a95678120cb34a95687120cb34a96578120cb34a96587120cb439a5678120cb439a5687120cb439a6578120cb439a6587120cb43a95678120cb43a95687120cb43a96578120) (.leaf 0xcb4365a987120cb56349a78120cb56349a87120cb5634a978120cb5634a987120cb56439a78120cb56439a87120cb5643a978120cb5643a987120cb65349a78120cb65349a87120cb6534a978120cb6534a987120cb65439a78120cb65439a87120cb6543a978120)) (.branch 66 (.leaf 0xcb876543a9120cb34569a78120cb34569a87120cb3456a978120cb3456a987120cb34659a78120cb34659a87120cb3465a978120cb3465a987120cb43569a78120cb43569a87120cb4356a978120cb4356a987120cb43659a78120cb43659a87120cb4365a978120) (.leaf 0xcb658743a9120cb7856349a120cb785634a9120cb7856439a120cb785643a9120cb7865349a120cb786534a9120cb7865439a120cb786543a9120cb8756349a120cb875634a9120cb8756439a120cb875643a9120cb8765349a120cb876534a9120cb8765439a120))) (.branch 69 (.branch 68 (.leaf 0xcb874365a9120cb5678349a120cb567834a9120cb5678439a120cb567843a9120cb5687349a120cb568734a9120cb5687439a120cb568743a9120cb6578349a120cb657834a9120cb6578439a120cb657843a9120cb6587349a120cb658734a9120cb6587439a120) (.leaf 0xcb438765a9120cb7834569a120cb783456a9120cb7834659a120cb783465a9120cb7843569a120cb784356a9120cb7843659a120cb784365a9120cb8734569a120cb873456a9120cb8734659a120cb873465a9120cb8743569a120cb874356a9120cb8743659a120)) (.branch 70 (.leaf 0xcb654387a9120cb3478569a120cb347856a9120cb3478659a120cb347865a9120cb3487569a120cb348756a9120cb3487659a120cb348765a9120cb4378569a120cb437856a9120cb4378659a120cb437865a9120cb4387569a120cb438756a9120cb4387659a120) (.branch 71 (.leaf 0xcb436587a9120cb5634789a120cb563478a9120cb5634879a120cb563487a9120cb5643789a120cb564378a9120cb5643879a120cb564387a9120cb6534789a120cb653478a9120cb6534879a120cb653487a9120cb6543789a120cb654378a9120cb6543879a120) (.leaf 0xc1a9876543b20cb3456789a120cb345678a9120cb3456879a120cb345687a9120cb3465789a120cb346578a9120cb3465879a120cb346587a9120cb4356789a120cb435678a9120cb4356879a120cb435687a9120cb4365789a120cb436578a9120cb4365879a120)))))))) (.branch 108 (.branch 90 (.branch 81 (.branch 76 (.branch 74 (.branch 73 (.leaf 0xc187a96543b20c19a785634b20c19a785643b20c19a786534b20c19a786543b20c19a875634b20c19a875643b20c19a876534b20c19a876543b20c1a9785634b20c1a9785643b20c1a9786534b20c1a9786543b20c1a9875634b20c1a9875643b20c1a9876534b20) (.leaf 0xc1a9658743b20c1789a5634b20c1789a5643b20c1789a6534b20c1789a6543b20c178a95634b20c178a95643b20c178a96534b20c178a96543b20c1879a5634b20c1879a5643b20c1879a6534b20c1879a6543b20c187a95634b20c187a95643b20c187a96534b20)) (.branch 75 (.leaf 0xc165a98743b20c19a567834b20c19a567843b20c19a568734b20c19a568743b20c19a657834b20c19a657843b20c19a658734b20c19a658743b20c1a9567834b20c1a9567843b20c1a9568734b20c1a9568743b20c1a9657834b20c1a9657843b20c1a9658734b20) (.leaf 0xc18765a943b20c1569a7834b20c1569a7843b20c1569a8734b20c1569a8743b20c156a97834b20c156a97843b20c156a98734b20c156a98743b20c1659a7834b20c1659a7843b20c1659a8734b20c1659a8743b20c165a97834b20c165a97843b20c165a98734b20))) (.branch 78 (.branch 77 (.leaf 0xc16587a943b20c178569a34b20c178569a43b20c17856a934b20c17856a943b20c178659a34b20c178659a43b20c17865a934b20c17865a943b20c187569a34b20c187569a43b20c18756a934b20c18756a943b20c187659a34b20c187659a43b20c18765a934b20) (.leaf 0xc1a9874365b20c156789a34b20c156789a43b20c15678a934b20c15678a943b20c156879a34b20c156879a43b20c15687a934b20c15687a943b20c165789a34b20c165789a43b20c16578a934b20c16578a943b20c165879a34b20c165879a43b20c16587a934b20)) (.branch 79 (.leaf 0xc187a94365b20c19a783456b20c19a783465b20c19a784356b20c19a784365b20c19a873456b20c19a873465b20c19a874356b20c19a874365b20c1a9783456b20c1a9783465b20c1a9784356b20c1a9784365b20c1a9873456b20c1a9873465b20c1a9874356b20) (.branch 80 (.leaf 0xc1a9438765b20c1789a3456b20c1789a3465b20c1789a4356b20c1789a4365b20c178a93456b20c178a93465b20c178a94356b20c178a94365b20c1879a3456b20c1879a3465b20c1879a4356b20c1879a4365b20c187a93456b20c187a93465b20c187a94356b20) (.leaf 0xc143a98765b20c19a347856b20c19a347865b20c19a348756b20c19a348765b20c19a437856b20c19a437865b20c19a438756b20c19a438765b20c1a9347856b20c1a9347865b20c1a9348756b20c1a9348765b20c1a9437856b20c1a9437865b20c1a9438756b20))))) (.branch 85 (.branch 83 (.branch 82 (.leaf 0xc18743a965b20c1349a7856b20c1349a7865b20c1349a8756b20c1349a8765b20c134a97856b20c134a97865b20c134a98756b20c134a98765b20c1439a7856b20c1439a7865b20c1439a8756b20c1439a8765b20c143a97856b20c143a97865b20c143a98756b20) (.leaf 0xc14387a965b20c178349a56b20c178349a65b20c17834a956b20c17834a965b20c178439a56b20c178439a65b20c17843a956b20c17843a965b20c187349a56b20c187349a65b20c18734a956b20c18734a965b20c187439a56b20c187439a65b20c18743a956b20)) (.branch 84 (.leaf 0xc1a9654387b20c134789a56b20c134789a65b20c13478a956b20c13478a965b20c134879a56b20c134879a65b20c13487a956b20c13487a965b20c143789a56b20c143789a65b20c14378a956b20c14378a965b20c143879a56b20c143879a65b20c14387a956b20) (.leaf 0xc165a94387b20c19a563478b20c19a563487b20c19a564378b20c19a564387b20c19a653478b20c19a653487b20c19a654378b20c19a654387b20c1a9563478b20c1a9563487b20c1a9564378b20c1a9564387b20c1a9653478b20c1a9653487b20c1a9654378b20))) (.branch 87 (.branch 86 (.leaf 0xc1a9436587b20c1569a3478b20c1569a3487b20c1569a4378b20c1569a4387b20c156a93478b20c156a93487b20c156a94378b20c156a94387b20c1659a3478b20c1659a3487b20c1659a4378b20c1659a4387b20c165a93478b20c165a93487b20c165a94378b20) (.leaf 0xc143a96587b20c19a345678b20c19a345687b20c19a346578b20c19a346587b20c19a435678b20c19a435687b20c19a436578b20c19a436587b20c1a9345678b20c1a9345687b20c1a9346578b20c1a9346587b20c1a9435678b20c1a9435687b20c1a9436578b20)) (.branch 88 (.leaf 0xc16543a987b20c1349a5678b20c1349a5687b20c1349a6578b20c1349a6587b20c134a95678b20c134a95687b20c134a96578b20c134a96587b20c1439a5678b20c1439a5687b20c1439a6578b20c1439a6587b20c143a95678b20c143a95687b20c143a96578b20) (.branch 89 (.leaf 0xc14365a987b20c156349a78b20c156349a87b20c15634a978b20c15634a987b20c156439a78b20c156439a87b20c15643a978b20c15643a987b20c165349a78b20c165349a87b20c16534a978b20c16534a987b20c165439a78b20c165439a87b20c16543a978b20) (.leaf 0xc1876543a9b20c134569a78b20c134569a87b20c13456a978b20c13456a987b20c134659a78b20c134659a87b20c13465a978b20c13465a987b20c143569a78b20c143569a87b20c14356a978b20c14356a987b20c143659a78b20c143659a87b20c14365a978b20)))))) (.branch 99 (.branch 94 (.branch 92 (.branch 91 (.leaf 0xc1658743a9b20c17856349ab20c1785634a9b20c17856439ab20c1785643a9b20c17865349ab20c1786534a9b20c17865439ab20c1786543a9b20c18756349ab20c1875634a9b20c18756439ab20c1875643a9b20c18765349ab20c1876534a9b20c18765439ab20) (.leaf 0xc1874365a9b20c15678349ab20c1567834a9b20c15678439ab20c1567843a9b20c15687349ab20c1568734a9b20c15687439ab20c1568743a9b20c16578349ab20c1657834a9b20c16578439ab20c1657843a9b20c16587349ab20c1658734a9b20c16587439ab20)) (.branch 93 (.leaf 0xc1438765a9b20c17834569ab20c1783456a9b20c17834659ab20c1783465a9b20c17843569ab20c1784356a9b20c17843659ab20c1784365a9b20c18734569ab20c1873456a9b20c18734659ab20c1873465a9b20c18743569ab20c1874356a9b20c18743659ab20) (.leaf 0xc1654387a9b20c13478569ab20c1347856a9b20c13478659ab20c1347865a9b20c13487569ab20c1348756a9b20c13487659ab20c1348765a9b20c14378569ab20c1437856a9b20c14378659ab20c1437865a9b20c14387569ab20c1438756a9b20c14387659ab20))) (.branch 96 (.branch 95 (.leaf 0xc1436587a9b20c15634789ab20c1563478a9b20c15634879ab20c1563487a9b20c15643789ab20c1564378a9b20c15643879ab20c1564387a9b20c16534789ab20c1653478a9b20c16534879ab20c1653487a9b20c16543789ab20c1654378a9b20c16543879ab20) (.leaf 0xc2a98765431b0c13456789ab20c1345678a9b20c13456879ab20c1345687a9b20c13465789ab20c1346578a9b20c13465879ab20c1346587a9b20c14356789ab20c1435678a9b20c14356879ab20c1435687a9b20c14365789ab20c1436578a9b20c14365879ab20)) (.branch 97 (.leaf 0xc287a965431b0c29a7856341b0c29a7856431b0c29a7865341b0c29a7865431b0c29a8756341b0c29a8756431b0c29a8765341b0c29a8765431b0c2a97856341b0c2a97856431b0c2a97865341b0c2a97865431b0c2a98756341b0c2a98756431b0c2a98765341b0) (.branch 98 (.leaf 0xc2a96587431b0c2789a56341b0c2789a56431b0c2789a65341b0c2789a65431b0c278a956341b0c278a956431b0c278a965341b0c278a965431b0c2879a56341b0c2879a56431b0c2879a65341b0c2879a65431b0c287a956341b0c287a956431b0c287a965341b0) (.leaf 0xc265a987431b0c29a5678341b0c29a5678431b0c29a5687341b0c29a5687431b0c29a6578341b0c29a6578431b0c29a6587341b0c29a6587431b0c2a95678341b0c2a95678431b0c2a95687341b0c2a95687431b0c2a96578341b0c2a96578431b0c2a96587341b0))))) (.branch 103 (.branch 101 (.branch 100 (.leaf 0xc28765a9431b0c2569a78341b0c2569a78431b0c2569a87341b0c2569a87431b0c256a978341b0c256a978431b0c256a987341b0c256a987431b0c2659a78341b0c2659a78431b0c2659a87341b0c2659a87431b0c265a978341b0c265a978431b0c265a987341b0) (.leaf 0xc26587a9431b0c278569a341b0c278569a431b0c27856a9341b0c27856a9431b0c278659a341b0c278659a431b0c27865a9341b0c27865a9431b0c287569a341b0c287569a431b0c28756a9341b0c28756a9431b0c287659a341b0c287659a431b0c28765a9341b0)) (.branch 102 (.leaf 0xc2a98743651b0c256789a341b0c256789a431b0c25678a9341b0c25678a9431b0c256879a341b0c256879a431b0c25687a9341b0c25687a9431b0c265789a341b0c265789a431b0c26578a9341b0c26578a9431b0c265879a341b0c265879a431b0c26587a9341b0) (.leaf 0xc287a943651b0c29a7834561b0c29a7834651b0c29a7843561b0c29a7843651b0c29a8734561b0c29a8734651b0c29a8743561b0c29a8743651b0c2a97834561b0c2a97834651b0c2a97843561b0c2a97843651b0c2a98734561b0c2a98734651b0c2a98743561b0))) (.branch 105 (.branch 104 (.leaf 0xc2a94387651b0c2789a34561b0c2789a34651b0c2789a43561b0c2789a43651b0c278a934561b0c278a934651b0c278a943561b0c278a943651b0c2879a34561b0c2879a34651b0c2879a43561b0c2879a43651b0c287a934561b0c287a934651b0c287a943561b0) (.leaf 0xc243a987651b0c29a3478561b0c29a3478651b0c29a3487561b0c29a3487651b0c29a4378561b0c29a4378651b0c29a4387561b0c29a4387651b0c2a93478561b0c2a93478651b0c2a93487561b0c2a93487651b0c2a94378561b0c2a94378651b0c2a94387561b0)) (.branch 106 (.leaf 0xc28743a9651b0c2349a78561b0c2349a78651b0c2349a87561b0c2349a87651b0c234a978561b0c234a978651b0c234a987561b0c234a987651b0c2439a78561b0c2439a78651b0c2439a87561b0c2439a87651b0c243a978561b0c243a978651b0c243a987561b0) (.branch 107 (.leaf 0xc24387a9651b0c278349a561b0c278349a651b0c27834a9561b0c27834a9651b0c278439a561b0c278439a651b0c27843a9561b0c27843a9651b0c287349a561b0c287349a651b0c28734a9561b0c28734a9651b0c287439a561b0c287439a651b0c28743a9561b0) (.leaf 0xc2a96543871b0c234789a561b0c234789a651b0c23478a9561b0c23478a9651b0c234879a561b0c234879a651b0c23487a9561b0c23487a9651b0c243789a561b0c243789a651b0c24378a9561b0c24378a9651b0c243879a561b0c243879a651b0c24387a9561b0))))))) (.branch 126 (.branch 117 (.branch 112 (.branch 110 (.branch 109 (.leaf 0xc265a943871b0c29a5634781b0c29a5634871b0c29a5643781b0c29a5643871b0c29a6534781b0c29a6534871b0c29a6543781b0c29a6543871b0c2a95634781b0c2a95634871b0c2a95643781b0c2a95643871b0c2a96534781b0c2a96534871b0c2a96543781b0) (.leaf 0xc2a94365871b0c2569a34781b0c2569a34871b0c2569a43781b0c2569a43871b0c256a934781b0c256a934871b0c256a943781b0c256a943871b0c2659a34781b0c2659a34871b0c2659a43781b0c2659a43871b0c265a934781b0c265a934871b0c265a943781b0)) (.branch 111 (.leaf 0xc243a965871b0c29a3456781b0c29a3456871b0c29a3465781b0c29a3465871b0c29a4356781b0c29a4356871b0c29a4365781b0c29a4365871b0c2a93456781b0c2a93456871b0c2a93465781b0c2a93465871b0c2a94356781b0c2a94356871b0c2a94365781b0) (.leaf 0xc26543a9871b0c2349a56781b0c2349a56871b0c2349a65781b0c2349a65871b0c234a956781b0c234a956871b0c234a965781b0c234a965871b0c2439a56781b0c2439a56871b0c2439a65781b0c2439a65871b0c243a956781b0c243a956871b0c243a965781b0))) (.branch 114 (.branch 113 (.leaf 0xc24365a9871b0c256349a781b0c256349a871b0c25634a9781b0c25634a9871b0c256439a781b0c256439a871b0c25643a9781b0c25643a9871b0c265349a781b0c265349a871b0c26534a9781b0c26534a9871b0c265439a781b0c265439a871b0c26543a9781b0) (.leaf 0xc2876543a91b0c234569a781b0c234569a871b0c23456a9781b0c23456a9871b0c234659a781b0c234659a871b0c23465a9781b0c23465a9871b0c243569a781b0c243569a871b0c24356a9781b0c24356a9871b0c243659a781b0c243659a871b0c24365a9781b0)) (.branch 115 (.leaf 0xc2658743a91b0c27856349a1b0c2785634a91b0c27856439a1b0c2785643a91b0c27865349a1b0c2786534a91b0c27865439a1b0c2786543a91b0c28756349a1b0c2875634a91b0c28756439a1b0c2875643a91b0c28765349a1b0c2876534a91b0c28765439a1b0) (.branch 116 (.leaf 0xc2874365a91b0c25678349a1b0c2567834a91b0c25678439a1b0c2567843a91b0c25687349a1b0c2568734a91b0c25687439a1b0c2568743a91b0c26578349a1b0c2657834a91b0c26578439a1b0c2657843a91b0c26587349a1b0c2658734a91b0c26587439a1b0) (.leaf 0xc2438765a91b0c27834569a1b0c2783456a91b0c27834659a1b0c2783465a91b0c27843569a1b0c2784356a91b0c27843659a1b0c2784365a91b0c28734569a1b0c2873456a91b0c28734659a1b0c2873465a91b0c28743569a1b0c2874356a91b0c28743659a1b0))))) (.branch 121 (.branch 119 (.branch 118 (.leaf 0xc2654387a91b0c23478569a1b0c2347856a91b0c23478659a1b0c2347865a91b0c23487569a1b0c2348756a91b0c23487659a1b0c2348765a91b0c24378569a1b0c2437856a91b0c24378659a1b0c2437865a91b0c24387569a1b0c2438756a91b0c24387659a1b0) (.leaf 0xc2436587a91b0c25634789a1b0c2563478a91b0c25634879a1b0c2563487a91b0c25643789a1b0c2564378a91b0c25643879a1b0c2564387a91b0c26534789a1b0c2653478a91b0c26534879a1b0c2653487a91b0c26543789a1b0c2654378a91b0c26543879a1b0)) (.branch 120 (.leaf 0xc1a98765432b0c23456789a1b0c2345678a91b0c23456879a1b0c2345687a91b0c23465789a1b0c2346578a91b0c23465879a1b0c2346587a91b0c24356789a1b0c2435678a91b0c24356879a1b0c2435687a91b0c24365789a1b0c2436578a91b0c24365879a1b0) (.leaf 0xc187a965432b0c19a7856342b0c19a7856432b0c19a7865342b0c19a7865432b0c19a8756342b0c19a8756432b0c19a8765342b0c19a8765432b0c1a97856342b0c1a97856432b0c1a97865342b0c1a97865432b0c1a98756342b0c1a98756432b0c1a98765342b0))) (.branch 123 (.branch 122 (.leaf 0xc1a96587432b0c1789a56342b0c1789a56432b0c1789a65342b0c1789a65432b0c178a956342b0c178a956432b0c178a965342b0c178a965432b0c1879a56342b0c1879a56432b0c1879a65342b0c1879a65432b0c187a956342b0c187a956432b0c187a965342b0) (.leaf 0xc165a987432b0c19a5678342b0c19a5678432b0c19a5687342b0c19a5687432b0c19a6578342b0c19a6578432b0c19a6587342b0c19a6587432b0c1a95678342b0c1a95678432b0c1a95687342b0c1a95687432b0c1a96578342b0c1a96578432b0c1a96587342b0)) (.branch 124 (.leaf 0xc18765a9432b0c1569a78342b0c1569a78432b0c1569a87342b0c1569a87432b0c156a978342b0c156a978432b0c156a987342b0c156a987432b0c1659a78342b0c1659a78432b0c1659a87342b0c1659a87432b0c165a978342b0c165a978432b0c165a987342b0) (.branch 125 (.leaf 0xc16587a9432b0c178569a342b0c178569a432b0c17856a9342b0c17856a9432b0c178659a342b0c178659a432b0c17865a9342b0c17865a9432b0c187569a342b0c187569a432b0c18756a9342b0c18756a9432b0c187659a342b0c187659a432b0c18765a9342b0) (.leaf 0xc1a98743652b0c156789a342b0c156789a432b0c15678a9342b0c15678a9432b0c156879a342b0c156879a432b0c15687a9342b0c15687a9432b0c165789a342b0c165789a432b0c16578a9342b0c16578a9432b0c165879a342b0c165879a432b0c16587a9342b0)))))) (.branch 135 (.branch 130 (.branch 128 (.branch 127 (.leaf 0xc187a943652b0c19a7834562b0c19a7834652b0c19a7843562b0c19a7843652b0c19a8734562b0c19a8734652b0c19a8743562b0c19a8743652b0c1a97834562b0c1a97834652b0c1a97843562b0c1a97843652b0c1a98734562b0c1a98734652b0c1a98743562b0) (.leaf 0xc1a94387652b0c1789a34562b0c1789a34652b0c1789a43562b0c1789a43652b0c178a934562b0c178a934652b0c178a943562b0c178a943652b0c1879a34562b0c1879a34652b0c1879a43562b0c1879a43652b0c187a934562b0c187a934652b0c187a943562b0)) (.branch 129 (.leaf 0xc143a987652b0c19a3478562b0c19a3478652b0c19a3487562b0c19a3487652b0c19a4378562b0c19a4378652b0c19a4387562b0c19a4387652b0c1a93478562b0c1a93478652b0c1a93487562b0c1a93487652b0c1a94378562b0c1a94378652b0c1a94387562b0) (.leaf 0xc18743a9652b0c1349a78562b0c1349a78652b0c1349a87562b0c1349a87652b0c134a978562b0c134a978652b0c134a987562b0c134a987652b0c1439a78562b0c1439a78652b0c1439a87562b0c1439a87652b0c143a978562b0c143a978652b0c143a987562b0))) (.branch 132 (.branch 131 (.leaf 0xc14387a9652b0c178349a562b0c178349a652b0c17834a9562b0c17834a9652b0c178439a562b0c178439a652b0c17843a9562b0c17843a9652b0c187349a562b0c187349a652b0c18734a9562b0c18734a9652b0c187439a562b0c187439a652b0c18743a9562b0) (.leaf 0xc1a96543872b0c134789a562b0c134789a652b0c13478a9562b0c13478a9652b0c134879a562b0c134879a652b0c13487a9562b0c13487a9652b0c143789a562b0c143789a652b0c14378a9562b0c14378a9652b0c143879a562b0c143879a652b0c14387a9562b0)) (.branch 133 (.leaf 0xc165a943872b0c19a5634782b0c19a5634872b0c19a5643782b0c19a5643872b0c19a6534782b0c19a6534872b0c19a6543782b0c19a6543872b0c1a95634782b0c1a95634872b0c1a95643782b0c1a95643872b0c1a96534782b0c1a96534872b0c1a96543782b0) (.branch 134 (.leaf 0xc1a94365872b0c1569a34782b0c1569a34872b0c1569a43782b0c1569a43872b0c156a934782b0c156a934872b0c156a943782b0c156a943872b0c1659a34782b0c1659a34872b0c1659a43782b0c1659a43872b0c165a934782b0c165a934872b0c165a943782b0) (.leaf 0xc143a965872b0c19a3456782b0c19a3456872b0c19a3465782b0c19a3465872b0c19a4356782b0c19a4356872b0c19a4365782b0c19a4365872b0c1a93456782b0c1a93456872b0c1a93465782b0c1a93465872b0c1a94356782b0c1a94356872b0c1a94365782b0))))) (.branch 139 (.branch 137 (.branch 136 (.leaf 0xc16543a9872b0c1349a56782b0c1349a56872b0c1349a65782b0c1349a65872b0c134a956782b0c134a956872b0c134a965782b0c134a965872b0c1439a56782b0c1439a56872b0c1439a65782b0c1439a65872b0c143a956782b0c143a956872b0c143a965782b0) (.leaf 0xc14365a9872b0c156349a782b0c156349a872b0c15634a9782b0c15634a9872b0c156439a782b0c156439a872b0c15643a9782b0c15643a9872b0c165349a782b0c165349a872b0c16534a9782b0c16534a9872b0c165439a782b0c165439a872b0c16543a9782b0)) (.branch 138 (.leaf 0xc1876543a92b0c134569a782b0c134569a872b0c13456a9782b0c13456a9872b0c134659a782b0c134659a872b0c13465a9782b0c13465a9872b0c143569a782b0c143569a872b0c14356a9782b0c14356a9872b0c143659a782b0c143659a872b0c14365a9782b0) (.leaf 0xc1658743a92b0c17856349a2b0c1785634a92b0c17856439a2b0c1785643a92b0c17865349a2b0c1786534a92b0c17865439a2b0c1786543a92b0c18756349a2b0c1875634a92b0c18756439a2b0c1875643a92b0c18765349a2b0c1876534a92b0c18765439a2b0))) (.branch 141 (.branch 140 (.leaf 0xc1874365a92b0c15678349a2b0c1567834a92b0c15678439a2b0c1567843a92b0c15687349a2b0c1568734a92b0c15687439a2b0c1568743a92b0c16578349a2b0c1657834a92b0c16578439a2b0c1657843a92b0c16587349a2b0c1658734a92b0c16587439a2b0) (.leaf 0xc1438765a92b0c17834569a2b0c1783456a92b0c17834659a2b0c1783465a92b0c17843569a2b0c1784356a92b0c17843659a2b0c1784365a92b0c18734569a2b0c1873456a92b0c18734659a2b0c1873465a92b0c18743569a2b0c1874356a92b0c18743659a2b0)) (.branch 142 (.leaf 0xc1654387a92b0c13478569a2b0c1347856a92b0c13478659a2b0c1347865a92b0c13487569a2b0c1348756a92b0c13487659a2b0c1348765a92b0c14378569a2b0c1437856a92b0c14378659a2b0c1437865a92b0c14387569a2b0c1438756a92b0c14387659a2b0) (.branch 143 (.leaf 0xc1436587a92b0c15634789a2b0c1563478a92b0c15634879a2b0c1563487a92b0c15643789a2b0c1564378a92b0c15643879a2b0c1564387a92b0c16534789a2b0c1653478a92b0c16534879a2b0c1653487a92b0c16543789a2b0c1654378a92b0c16543879a2b0) (.leaf 0xc13456789a2b0c1345678a92b0c13456879a2b0c1345687a92b0c13465789a2b0c1346578a92b0c13465879a2b0c1346587a92b0c14356789a2b0c1435678a92b0c14356879a2b0c1435687a92b0c14365789a2b0c1436578a92b0c14365879a2b0)))))))))

private def codeAt (i : Nat) : Nat :=
  ((packed.get (i / 16)) >>> (52 * (i % 16))) % (2^52)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem sameCodes : (List.range 2303).map codeAt = E19StarInsidePermutations.codes := by
  decide +kernel

theorem code_mem (i : Nat) (hi : i < 2303) : codeAt i ∈ E19StarInsidePermutations.codes := by
  rw [← sameCodes]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end E19StarInsideCodeIndex
end

section
/- Check inside-star coverage using one symmetry witness for each rejected prefix. -/

open Finset
open E19StarInsideEnumeration E19StarInsidePrefixSearch E19StarOutsidePrefixSearch
open E19StarLayoutOrder E19StarOutsideMaskMap
open E19H3Case5BitPartition (compatible)
open E19H3SmallTables E19H3SmallCases

namespace E19StarInsideCertificateTree

private inductive Certificate where
  | skip : Nat → Certificate
  | color : Nat → Certificate
  | branch : List Certificate → Certificate

private def sortedMasks (xs : List Nat) : List Nat := xs.dedup.insertionSort (· ≤ ·)

private theorem sortedMasks_eq (xs : List Nat) :
    sortedMasks xs = xs.toFinset.sort (· ≤ ·) := by
  have hp : (sortedMasks xs).Perm xs.dedup := List.perm_insertionSort _ _
  have hnd : (sortedMasks xs).Nodup := hp.nodup_iff.mpr (List.nodup_dedup _)
  have hs : (sortedMasks xs).SortedLT :=
    (List.pairwise_insertionSort _ _).sortedLE.sortedLT_of_nodup hnd
  exact hs.eq_of_mem_iff (sortedLT_sort _) (fun m => by
    rw [hp.mem_iff,List.mem_dedup,mem_sort,List.mem_toFinset])

private def smaller (xs : List Nat) (code : Nat) : Bool :=
  Nat.blt (weight (sortedMasks (xs.map (mapMask code)))) (weight xs)

private def skipValid (xs : List Nat) (i : Nat) : Bool :=
  Nat.blt i 2303 && smaller xs (E19StarInsideCodeIndex.codeAt i)

private theorem skip_ne_prefix (xs : List Nat) (i : Nat)
    (hskip : skipValid xs i = true) (hmin : prefixOK xs = true) : False := by
  obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp hskip
  have hc := E19StarInsideCodeIndex.code_mem i (Nat.blt_eq.mp hi)
  have hle := Nat.ble_eq.mp (List.all_eq_true.mp hmin _ hc)
  unfold smaller at hs
  rw [sortedMasks_eq] at hs
  exact (Nat.not_lt_of_ge hle) (Nat.blt_eq.mp hs)

private def checkWith (accept : List Nat → Nat → Bool) (n : Nat) :
    List Nat → List Nat → Certificate → Bool :=
  Nat.rec
    (fun initial _ cert =>
      match cert with
      | .skip i => skipValid initial i
      | .color p => !admissible (start ++ initial) || accept (start ++ initial) p
      | .branch _ => false)
    (fun _ previous initial pool cert =>
      match cert with
      | .skip i => skipValid initial i
      | .color _ => false
      | .branch proofs =>
        zipAll (fun m c => previous (initial ++ [m])
          (pool.filter fun k => Nat.blt m k && compatible m k) c) pool proofs)
    n

theorem soundWith (accept : List Nat → Nat → Bool) (n : Nat) (initial pool : List Nat)
    (cert : Certificate) (hcert : checkWith accept n initial pool cert = true)
    (hmin : prefixOK initial = true)
    (G : List Nat) (hG : G ∈ grow prefixOK n initial pool)
    (hadm : admissible (start ++ G) = true) :
    ∃ pack, accept (start ++ G) pack = true := by
  induction n generalizing initial pool cert G with
  | zero =>
    cases cert with
    | skip i => exact False.elim (skip_ne_prefix initial i hcert hmin)
    | color p =>
      have he : G = initial := List.mem_singleton.mp hG
      subst G
      have h : (!admissible (start ++ initial) || accept (start ++ initial) p) = true := hcert
      exact ⟨p,by simpa only [hadm,Bool.not_true,Bool.false_or] using h⟩
    | branch _ => contradiction
  | succ n ih =>
    cases cert with
    | skip i => exact False.elim (skip_ne_prefix initial i hcert hmin)
    | color _ => contradiction
    | branch proofs =>
      obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp hG
      by_cases hh : prefixOK (initial ++ [m]) = true
      · simp only [hh,if_true] at hG
        have hc : zipAll (fun m c => checkWith accept n (initial ++ [m])
            (pool.filter fun k => Nat.blt m k && compatible m k) c) pool proofs = true := hcert
        obtain ⟨c,hc⟩ := zipAll_exists _ _ _ hc hm
        exact ih _ _ c hc hh G hG hadm
      · simp [hh] at hG

private abbrev check := checkWith E19StarPackedColorCheck.valid

theorem sound (n : Nat) (initial pool : List Nat) (cert : Certificate)
    (hcert : check n initial pool cert = true)
    (hmin : prefixOK initial = true)
    (G : List Nat) (hG : G ∈ grow prefixOK n initial pool)
    (hadm : admissible (start ++ G) = true) :
    ∃ pack, E19StarPackedColorCheck.valid (start ++ G) pack = true :=
  soundWith E19StarPackedColorCheck.valid n initial pool cert hcert hmin G hG hadm

theorem cover_step (n : Nat) (initial pool : List Nat)
    (next : ∀ m ∈ pool, prefixOK (initial ++ [m]) = true →
      ∀ G ∈ grow prefixOK n (initial ++ [m])
        (pool.filter fun k => Nat.blt m k && compatible m k),
          admissible (start ++ G) = true →
          ∃ p, E19StarPackedColorCheck.valid (start ++ G) p = true) :
    ∀ G ∈ grow prefixOK (n+1) initial pool, admissible (start ++ G) = true →
      ∃ p, E19StarPackedColorCheck.valid (start ++ G) p = true := by
  intro G hG hadm
  obtain ⟨m,hm,hchild⟩ := List.mem_flatMap.mp hG
  by_cases h : prefixOK (initial ++ [m]) = true
  · simp only [h,if_true] at hchild
    exact next m hm h G hchild hadm
  · simp [h] at hchild

theorem coverage (n : Nat) (allowed : List Nat) (cert : Certificate)
    (hcert : check n [] allowed cert = true) :
    ∀ G ∈ (prunedFrom n allowed).filter admissible, ∃ pack, E19StarPackedColorCheck.valid G pack = true := by
  have hempty : prefixOK [] = true := by
    apply List.all_eq_true.mpr
    intro c _
    rfl
  intro G hG
  obtain ⟨hmem,hadm⟩ := List.mem_filter.mp hG
  obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hmem
  exact sound n [] allowed cert hcert hempty tail htail hadm

end E19StarInsideCertificateTree
end

section
/- Preserve the degree of the point outside the support of an inside star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarInsideLayouts
open E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19H3Case5BitPartition (encodeBlock)
open E19StarCanonBase (decode decode_encode)
open E19StarInsidePairCoverage (Good)

namespace E19StarInsideLayoutCount

private theorem preserves_symm {e : Fin 13 ≃ Fin 13}
    (he : E19StarInsidePermutations.preserves e) : E19StarInsidePermutations.preserves e.symm := by
  obtain ⟨h0,hP,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply 0)
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hP]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem colorWith (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (P : Nat → Prop)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card))
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      P (((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card) →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∀ e : Fin 13 ≃ Fin 13,
        (∀ B, B ∈ layout D ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B) →
        ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S := L3.filter fun A => v ∈ A
  let R := L3 \ S
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hbS : b ∈ S := mem_filter.mpr ⟨hbL3,hvb⟩
  have hSL3 : S ⊆ L3 := filter_subset _ _
  have hSL : S ⊆ L := hSL3.trans (filter_subset _ _)
  have hRL : R ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hS3 (A : Block) (hA : A ∈ S) (hne : A ≠ b) : A.card = 3 ∧ v ∈ A :=
    ⟨(hb3 A (hSL hA) hne).antisymm (mem_filter.mp (hSL3 hA)).2,(mem_filter.mp hA).2⟩
  have hR3 (A : Block) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hA3,hnS⟩ := mem_sdiff.mp hA
    have hne : A ≠ b := fun he => hnS (he ▸ hbS)
    exact ⟨(hb3 A (hRL hA) hne).antisymm (mem_filter.mp hA3).2,
      fun h => hnS (mem_filter.mpr ⟨hA3,h⟩)⟩
  obtain ⟨e0,he00,he0b,he0S⟩ := canonical S v hS5 hS12 b hbS hb4 hvb hS3
    (fun A hA B hB => hlin A (hSL hA) B (hSL hB))
  obtain ⟨q,hq,hmin⟩ := E19StarInsidePermutations.minimal (R.image (Finset.image e0.symm))
  let e := q.symm.trans e0
  obtain ⟨hq0,hqP,hqB⟩ := preserves_symm hq
  have he0 : e 0 = v := by
    change e0 (q.symm 0) = v
    rw [hq0,he00]
  have heSym : (Finset.image e : Block → Block) =
      Finset.image e0 ∘ Finset.image q.symm := by
    funext A
    change A.image (fun a => e0 (q.symm a)) = (A.image q.symm).image e0
    rw [image_image]
    rfl
  have heS : petals.image (Finset.image e) = S.erase b := by
    rw [heSym,← image_image,hqP,he0S]
  have heb : base.image e = b := by rw [heSym,Function.comp_apply,hqB,he0b]
  let norm := (Finset.image e.symm : Block → Block)
  let D := R.image norm
  have heD : D = (R.image (Finset.image e0.symm)).image (Finset.image q) := by
    unfold D
    rw [image_image]
    congr 1
    funext A
    change A.image (fun a => q (e0.symm a)) = (Finset.image q ∘ Finset.image e0.symm) A
    rw [Function.comp_apply,image_image]
    rfl
  let F := (Finset.image e : Block → Block)
  have hinv (A : Block) : F (norm A) = A := by simp [F,norm,image_image]
  have hnormF (A : Block) : norm (F A) = A := by simp [F,norm,image_image]
  have hF : Function.Injective F := image_injective e.injective
  have hnorm : Function.Injective norm := image_injective e.symm.injective
  have hDcard : D.card = n-5 := by
    rw [show D.card = R.card from card_image_of_injective _ hnorm,show R = L3 \ S from rfl,
      card_sdiff_of_subset hSL3,hcard,hS5]
  have hDF : D.image F = R := by
    rw [show D = R.image norm from rfl,image_image]
    have he : F ∘ norm = id := funext hinv
    rw [he,image_id]
  have hDFmem (A : Block) (hA : A ∈ D) : F A ∈ R := hDF ▸ mem_image_of_mem F hA
  have hD3 (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨ha,hnot⟩ := hR3 (F A) (hDFmem A hA)
    have hc : (F A).card = A.card := card_image_of_injective _ e.injective
    exact ⟨hc.symm.trans ha,fun hv => hnot (he0 ▸ mem_image_of_mem e hv)⟩
  have hside (A B : Block) : (A ∩ B).card = (F A ∩ F B).card := by
    change _ = (A.image e ∩ B.image e).card
    rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
  have hDb (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ insert base petals) :
      (A ∩ B).card ≤ 1 := by
    have hBS : F B ∈ S := by
      rcases mem_insert.mp hB with rfl | hB
      · exact show base.image e ∈ S from heb.symm ▸ hbS
      · exact (mem_erase.mp (heS ▸ mem_image_of_mem F hB)).2
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hSL hBS)
      (fun he => (mem_sdiff.mp (hDFmem A hA)).2 (he.symm ▸ hBS))
  have hDD (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ D) (he : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hRL (hDFmem B hB)) (fun h => he (hF h))
  have hwhole : (insert base (petals ∪ D)).image F = L3 := by
    rw [image_insert,image_union,hDF,show F base = b from heb,show petals.image F = S.erase b from heS]
    rw [← insert_union,insert_erase hbS,union_sdiff_of_subset hSL3]
  have hdegree (w : Fin 13) :
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card =
        (L3.filter fun A => e w ∈ A).card := by
    let Z := insert base (petals ∪ D)
    have hw (A : Block) : w ∈ A ↔ e w ∈ F A := by simp [F]
    have he : (Z.filter fun A => w ∈ A).image F = L3.filter (fun A => e w ∈ A) := by
      rw [← hwhole]
      ext B
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨A,⟨hA,hwA⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(hw A).mp hwA⟩
      · rintro ⟨⟨A,hA,rfl⟩,hwA⟩
        exact ⟨A,⟨hA,(hw A).mpr hwA⟩,rfl⟩
    rw [← show ((Z.filter fun A => w ∈ A).image F).card =
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card from card_image_of_injective _ hF,he]
  have hout : e 12 ∉ S.biUnion id := by
    rintro hw
    obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
    by_cases hAb : A = b
    · subst A
      have he : e 12 ∈ base.image e := heb.symm ▸ hwA
      exact (by decide : (12 : Fin 13) ∉ base) (by simpa using he)
    · have hA' : A ∈ petals.image F := heS.symm ▸ mem_erase.mpr ⟨hAb,hA⟩
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      have hb12 : ∀ k : Fin 5, (12 : Fin 13) ∉ petal k := by decide +kernel
      exact hb12 i (by simpa [F] using hwA)
  refine lookup D hDcard hD3 hDb hDD
    (fun w => (hdegree w).trans_le (hmax (e w))) ((hdegree 12).symm ▸ hfree (e 12) hout)
    (fun r hr => by simpa only [heD] using hmin r hr) e.symm ?_
  intro A
  rw [mem_layout]
  constructor
  · intro hA
    have hFA : F A ∈ L3 := hwhole ▸ mem_image_of_mem F hA
    exact ⟨F A,(mem_filter.mp hFA).1,(mem_filter.mp hFA).2,hnormF A⟩
  · rintro ⟨B,hB,hB3,rfl⟩
    have hB3' : B ∈ L3 := mem_filter.mpr ⟨hB,hB3⟩
    rw [← hwhole] at hB3'
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB3'
    have he : (F C).image e.symm = C := hnormF C
    rwa [he]

private def freeDegree (G : List Nat) : Nat := G.countP (fun m => m.testBit 12)

theorem freeDegree_eq (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) :
    freeDegree ((layout D).map encodeBlock) =
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card := by
  have hset : (layout D).toFinset = insert base (petals ∪ D) := by
    ext A
    exact List.mem_toFinset.trans (mem_layout D A)
  have hb (A : Block) : (encodeBlock A).testBit 12 = decide ((12 : Fin 13) ∈ A) := by
    have he : ((12 : Fin 13) ∈ decode (encodeBlock A)) ↔ (12 : Fin 13) ∈ A := by rw [decode_encode]
    simp only [decode,mem_filter,mem_univ,true_and] at he
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  unfold freeDegree
  rw [List.countP_map]
  simp only [Function.comp_def,hb]
  rw [← (layout_nodup D hD).card_eq_countP,hset]

theorem colorWithFreeDegree (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (P : Nat → Prop)
    (hfree : ∃ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id ∧
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card))
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible, P (freeDegree G) → Good G) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let S := ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id
  let U : Finset (Fin 13) := univ \ S
  have hU : U.card = 1 := by simp [U,card_sdiff_of_subset (subset_univ S),S,hS12]
  obtain ⟨u,hu,hd⟩ := hfree
  have hdegree (w : Fin 13) (hw : w ∉ S) :
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card) := by
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w,hw⟩
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u,hu⟩
    have hh : w = u := card_le_one.mp hU.le w hwU u huU
    simpa [hh] using hd
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax P hdegree ?_
  intro D hDcard hD hside hlinD hmaxD hfreeD hmin e he
  have hm := complete_pruned D (n-5) hDcard hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  have hd' : P (freeDegree ((layout D).map encodeBlock)) := by rwa [freeDegree_eq D hD]
  rcases covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩) hd' with ⟨p,hp⟩ | ⟨f,g,c,hc⟩
  · exact E19StarColorTransport.color L e hsize hlin (layout D) he p
      (E19StarPackedColorCheck.valid_sound _ _ hp)
  · exact E19StarPairAvailabilityCert.transport L e hsize hlin (layout D) he f g c hc

end E19StarInsideLayoutCount
end

section
/- Split normalized off-star triples by whether they contain the free point. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19StarOutsidePrefixOrder E19StarOutsidePrefixSearch
open E19StarInsideLayoutCount (freeDegree)
open E19H3Case5BitPartition (encodeBlock compatible)

/-! Recover sorted compatible selections from a successful prefix enumeration. -/

open E19StarOutsidePrefixSearch
open E19H3Case5BitPartition (compatible)

namespace E19StarGrowSound

theorem selections {test : List Nat → Bool} {n : Nat} {initial pool vals : List Nat}
    (h : vals ∈ grow test n initial pool) :
    ∃ xs, vals = initial ++ xs ∧ xs.length = n ∧ (∀ x ∈ xs, x ∈ pool) ∧
      xs.Pairwise (· < ·) ∧ xs.Pairwise (fun a b => compatible a b = true) ∧
      ∀ k, 0 < k → k ≤ n → test (initial ++ xs.take k) = true := by
  induction n generalizing initial pool vals with
  | zero =>
    simp only [grow,List.mem_singleton] at h
    subst vals
    refine ⟨[],by simp, rfl, by simp, List.Pairwise.nil,List.Pairwise.nil, ?_⟩
    intro k hk hle
    omega
  | succ n ih =>
    obtain ⟨m,hm,ht⟩ := List.mem_flatMap.mp h
    change vals ∈ (if test (initial ++ [m]) then
      grow test n (initial ++ [m]) (pool.filter fun k => Nat.blt m k && compatible m k) else []) at ht
    split at ht
    next htest =>
      obtain ⟨tail,he,hlen,hpool,hs,hc,hprefix⟩ := ih ht
      have hprev (y : Nat) (hy : y ∈ tail) := List.mem_filter.mp (hpool y hy)
      refine ⟨m::tail,by simpa only [List.append_assoc,List.singleton_append] using he,
        by simp [hlen], ?_, List.pairwise_cons.mpr ⟨?_,hs⟩,
        List.pairwise_cons.mpr ⟨?_,hc⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hm
        · exact (hprev _ hy).1
      · intro y hy
        exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (hprev y hy).2).1
      · intro y hy
        exact (Bool.and_eq_true_iff.mp (hprev y hy).2).2
      · intro k hk hle
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        by_cases hj : j = 0
        · subst j
          simpa using htest
        · simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using
            hprefix j (by omega) (by omega)
    · simp at ht

end E19StarGrowSound

namespace E19StarInsideFreeLayouts

private def lowPool : List Nat := pool.filter fun m => !m.testBit 12

private def highPool (lo : List Nat) : List Nat :=
  pool.filter fun m => m.testBit 12 && lo.all fun k => Nat.blt k m && compatible k m

private theorem bit_twelve (m : Nat) (hm : m < 8192) :
    m.testBit 12 = true ↔ 4096 ≤ m := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change m / 4096 % 2 = 1 ↔ 4096 ≤ m
  omega

private theorem partition (xs : List Nat) (hs : xs.Pairwise (· < ·))
    (hb : ∀ m ∈ xs, m < 8192) :
    ∃ lo hi, xs = lo ++ hi ∧ (∀ m ∈ lo, m.testBit 12 = false) ∧
      (∀ m ∈ hi, m.testBit 12 = true) ∧ hi.length = xs.countP (fun m => m.testBit 12) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hs
    cases ht : a.testBit 12 with
    | false =>
      obtain ⟨lo,hi,he,hlo,hhi,hlen⟩ := ih hs (fun m hm => hb m (List.mem_cons_of_mem _ hm))
      refine ⟨a::lo,hi,by rw [List.cons_append,← he], ?_,hhi,by simpa [List.countP_cons,ht] using hlen⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      · exact hlo m hm
    | true =>
      have hb' := (bit_twelve a (hb a (by simp))).mp ht
      have hall : ∀ m ∈ a::xs, m.testBit 12 = true := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ht
        · exact (bit_twelve m (hb m (List.mem_cons_of_mem _ hm))).mpr
            (hb'.trans (ha m hm).le)
      refine ⟨[],a::xs,rfl,by simp,hall,?_⟩
      have hle := List.countP_le_length (l := a::xs) (p := fun m => m.testBit 12)
      by_contra hn
      obtain ⟨m,hm,hfalse⟩ := List.countP_lt_length_iff.mp (by omega :
        (a::xs).countP (fun m => m.testBit 12) < (a::xs).length)
      simp [hall m hm] at hfalse

theorem cover {D : Finset Block} {n d : Nat}
    (hcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert E19StarInsideCanon.base E19StarInsideCanon.petals,
      (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hdegree : freeDegree ((layout D).map encodeBlock) = d)
    (hmin : ∀ e : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves e →
      E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image e))) :
    ∃ lo ∈ grow prefixOK (n-d) [] lowPool, prefixOK lo = true ∧
      ∃ G ∈ grow prefixOK d lo (highPool lo), (layout D).map encodeBlock = start ++ G := by
  obtain ⟨hp,hs,hc⟩ := mask_geometry D hD hside hlin
  have hinj : Function.Injective encodeBlock := fun A B he =>
    (E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode B))
  have hlen : (masks D).length = n := by
    rw [masks,length_sort,card_image_of_injective _ hinj,hcard]
  rw [layout_eq,freeDegree,List.countP_append] at hdegree
  have hstart : start.countP (fun m => m.testBit 12) = 0 := by decide
  rw [hstart,zero_add] at hdegree
  obtain ⟨lo,hi,he,hlo,hhi,hhlen⟩ := partition (masks D) hs (fun m hm =>
    by
      have hpool := hp m hm
      rw [E19StarInsideEnumeration.pool_eq] at hpool
      exact List.mem_range.mp (List.mem_of_mem_filter hpool))
  rw [hdegree] at hhlen
  have hllen : lo.length = n-d := by
    have hh := congrArg List.length he
    simp only [hlen,List.length_append,hhlen] at hh
    omega
  have hminlo (k : Nat) (hk : k ≤ lo.length) : prefixOK (lo.take k) = true := by
    have hh : k ≤ (masks D).length := by rw [hlen]; omega
    simpa only [he,List.take_append_of_le_length hk] using prefixOK_of_minimal D k hh hmin
  have hminhi (k : Nat) (hk : k ≤ d) : prefixOK (lo ++ hi.take k) = true := by
    have hh : lo.length + k ≤ (masks D).length := by
      rw [he,List.length_append,hhlen]
      exact Nat.add_le_add_left hk _
    simpa only [he,List.take_length_add_append] using prefixOK_of_minimal D (lo.length+k) hh hmin
  have hpl (m : Nat) (hm : m ∈ lo) : m ∈ lowPool :=
    List.mem_filter.mpr ⟨hp m (he ▸ List.mem_append_left _ hm),by simp [hlo m hm]⟩
  have hph (m : Nat) (hm : m ∈ hi) : m ∈ highPool lo := by
    refine List.mem_filter.mpr ⟨hp m (he ▸ List.mem_append_right _ hm),
      Bool.and_eq_true_iff.mpr ⟨hhi m hm,List.all_eq_true.mpr ?_⟩⟩
    intro k hk
    have h₁ := (List.pairwise_append.mp (he ▸ hs)).2.2 k hk m hm
    have h₂ := (List.pairwise_append.mp (he ▸ hc)).2.2 k hk m hm
    exact Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr h₁,h₂⟩
  have hlc := E19StarOutsideEnumeration.mem_choose lo lowPool hpl
    (List.pairwise_append.mp (he ▸ hs)).1 (List.pairwise_append.mp (he ▸ hc)).1
  have hhc := E19StarOutsideEnumeration.mem_choose hi (highPool lo) hph
    (List.pairwise_append.mp (he ▸ hs)).2.1 (List.pairwise_append.mp (he ▸ hc)).2.1
  rw [hllen] at hlc
  rw [hhlen] at hhc
  refine ⟨lo,?_,by simpa using hminlo lo.length le_rfl,lo ++ hi,
    grow_complete _ d lo _ hi hhc hminhi,by simp only [layout_eq,he]⟩
  simpa only [List.nil_append] using grow_complete _ (n-d) [] lowPool lo hlc
    (fun k hk => by simpa only [List.nil_append] using hminlo k (by omega))

theorem cover_of_pruned {G : List Nat} {n d : Nat}
    (hG : G ∈ pruned n) (hdegree : freeDegree G = d) :
    ∃ lo ∈ grow prefixOK (n-d) [] lowPool, prefixOK lo = true ∧
      ∃ all ∈ grow prefixOK d lo (highPool lo), G = start ++ all := by
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hG
  obtain ⟨ys,he,hlen,hp,hs,hc,hprefix⟩ := E19StarGrowSound.selections hxs
  simp only [List.nil_append] at he hprefix
  subst xs
  have hstart : start.countP (fun m => m.testBit 12) = 0 := by decide
  rw [freeDegree,List.countP_append,hstart,zero_add] at hdegree
  obtain ⟨lo,hi,he,hlo,hhi,hhlen⟩ := partition ys hs (fun m hm =>
    by
      have hpool := hp m hm
      rw [E19StarInsideEnumeration.pool_eq] at hpool
      exact List.mem_range.mp (List.mem_of_mem_filter hpool))
  rw [hdegree] at hhlen
  have hllen : lo.length = n-d := by
    have hh := congrArg List.length he
    simp only [hlen,List.length_append,hhlen] at hh
    omega
  have hemp : prefixOK [] = true := by
    apply List.all_eq_true.mpr
    intro c _
    simp only [List.map_nil,List.toFinset_nil,Finset.sort_empty]
    exact Nat.ble_eq.mpr le_rfl
  have hprefix' (k : Nat) (hk : k ≤ n) : prefixOK (ys.take k) = true := by
    by_cases h : k = 0
    · simpa [h] using hemp
    · exact hprefix k (by omega) hk
  have hminlo (k : Nat) (hk : k ≤ lo.length) : prefixOK (lo.take k) = true := by
    simpa only [he,List.take_append_of_le_length hk] using hprefix' k (by omega)
  have hminhi (k : Nat) (hk : k ≤ d) : prefixOK (lo ++ hi.take k) = true := by
    have hh : lo.length + k ≤ ys.length := by
      rw [he,List.length_append,hhlen]
      exact Nat.add_le_add_left hk _
    simpa only [he,List.take_length_add_append] using hprefix' (lo.length+k) (hlen ▸ hh)
  have hpl (m : Nat) (hm : m ∈ lo) : m ∈ lowPool :=
    List.mem_filter.mpr ⟨hp m (he ▸ List.mem_append_left _ hm),by simp [hlo m hm]⟩
  have hph (m : Nat) (hm : m ∈ hi) : m ∈ highPool lo := by
    refine List.mem_filter.mpr ⟨hp m (he ▸ List.mem_append_right _ hm),
      Bool.and_eq_true_iff.mpr ⟨hhi m hm,List.all_eq_true.mpr ?_⟩⟩
    intro k hk
    have h₁ := (List.pairwise_append.mp (he ▸ hs)).2.2 k hk m hm
    have h₂ := (List.pairwise_append.mp (he ▸ hc)).2.2 k hk m hm
    exact Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr h₁,h₂⟩
  have hlc := E19StarOutsideEnumeration.mem_choose lo lowPool hpl
    (List.pairwise_append.mp (he ▸ hs)).1 (List.pairwise_append.mp (he ▸ hc)).1
  have hhc := E19StarOutsideEnumeration.mem_choose hi (highPool lo) hph
    (List.pairwise_append.mp (he ▸ hs)).2.1 (List.pairwise_append.mp (he ▸ hc)).2.1
  rw [hllen] at hlc
  rw [hhlen] at hhc
  refine ⟨lo,?_,by simpa using hminlo lo.length le_rfl,lo ++ hi,
    grow_complete _ d lo _ hi hhc hminhi,congrArg (start ++ ·) he⟩
  simpa only [List.nil_append] using grow_complete _ (n-d) [] lowPool lo hlc
    (fun k hk => by simpa only [List.nil_append] using hminlo k (by omega))

end E19StarInsideFreeLayouts
end

section
/- Compute the point-degree bound with six masks for all thirteen points. -/

namespace E19StarDegreeMask

private structure Counts where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  six : Nat

private def masks : List Nat → Counts
  | [] => ⟨0,0,0,0,0,0⟩
  | b :: rest =>
    match masks rest with
    | ⟨one,two,three,four,five,six⟩ =>
      ⟨one ||| b, two ||| (b &&& one), three ||| (b &&& two),
        four ||| (b &&& three), five ||| (b &&& four), six ||| (b &&& five)⟩

private theorem masks_correct (L : List Nat) (i : Nat) :
    let d := L.countP (fun m => m.testBit i)
    ((masks L).one.testBit i = true ↔ 1 ≤ d) ∧
    ((masks L).two.testBit i = true ↔ 2 ≤ d) ∧
    ((masks L).three.testBit i = true ↔ 3 ≤ d) ∧
    ((masks L).four.testBit i = true ↔ 4 ≤ d) ∧
    ((masks L).five.testBit i = true ↔ 5 ≤ d) ∧
    ((masks L).six.testBit i = true ↔ 6 ≤ d) := by
  induction L with
  | nil => simp [masks]
  | cons b L ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    cases hr : masks L with
    | mk a1 a2 a3 a4 a5 a6 =>
      simp only [hr] at h1 h2 h3 h4 h5 h6
      cases hb : b.testBit i <;>
        simp [masks,hr,Nat.testBit_or,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
          hb,List.countP_cons,-List.countP_pos_iff,-List.one_le_countP_iff,
          h1,h2,h3,h4,h5,h6] <;> omega

private def check (L : List Nat) : Bool := ((masks L).six &&& 8191) == 0

private theorem check_spec (L : List Nat) :
    check L = true ↔ ∀ i < 13, L.countP (fun m => m.testBit i) ≤ 5 := by
  rw [check,beq_iff_eq]
  have hbit (i : Nat) : (8191 : Nat).testBit i = decide (i < 13) := by
    change (2^13-1 : Nat).testBit i = _
    exact Nat.testBit_two_pow_sub_one 13 i
  constructor
  · intro he i hi
    have hb := congrArg (fun m : Nat => m.testBit i) he
    rw [Nat.testBit_land,hbit,decide_eq_true hi,Bool.and_true] at hb
    by_contra hn
    have h := (masks_correct L i).2.2.2.2.2.mpr (by omega)
    simp [h] at hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land,hbit]
    by_cases hi : i < 13
    · have hn : (masks L).six.testBit i = false := by
        by_contra hn
        have ht : (masks L).six.testBit i = true := by simpa using hn
        have hl := (masks_correct L i).2.2.2.2.2.mp ht
        have hu := h i hi
        omega
      simp [hi,hn]
    · simp [hi]

theorem inside_eq (L : List Nat) : E19StarInsideEnumeration.admissible L = check L := by
  apply Bool.eq_iff_iff.mpr
  rw [check_spec]
  simp only [E19StarInsideEnumeration.admissible,List.all_eq_true,List.mem_finRange,true_implies,
    Nat.ble_eq]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

end E19StarDegreeMask
end

section
/- Cache the thirteen neighborhood masks for a compact pair-sum check. -/

open E19StarPairAvailabilityCert
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityFast

private def clip (L : List Nat) (i : Nat) : Nat := E19StarCompletionFast.neighbors i L &&& 8191

private def matrix (L : List Nat) : Nat :=
  (List.range 13).foldl (fun s i => add s i (clip L i)) 0

private theorem slot_fold (L : List Nat) (is : List Nat) (s n : Nat) :
    slot (is.foldl (fun s i => add s i (clip L i)) s) n =
      if n ∈ is then clip L n ||| slot s n else slot s n := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    have hb : clip L i < 2^13 := Nat.and_lt_two_pow _ (by decide : (8191 : Nat) < 2^13)
    rw [List.foldl_cons,ih,slot_add _ _ _ _ hb]
    by_cases h : i = n
    · subst n
      by_cases hi : i ∈ is <;> simp [hi]
    · have hn : n ≠ i := fun he => h he.symm
      simp [h,hn]

private theorem bit_matrix (L : List Nat) (i j : Nat) (hi : i < 13) (hj : j < 13) :
    (slot (matrix L) i).testBit j = (E19StarCompletionFast.neighbors i L).testBit j := by
  have hm : i ∈ List.range 13 := List.mem_range.mpr hi
  rw [matrix,slot_fold,if_pos hm]
  have hz : slot 0 i = 0 := by simp [slot]
  rw [hz,Nat.or_zero,clip,Nat.testBit_land]
  have hb : (8191 : Nat).testBit j = true := by
    change (2^13-1 : Nat).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  simp [hb]

private def availableCached (M f g : Nat) (R : Nat × Nat) : Bool :=
  Nat.blt R.2 13 && (List.range 13).all fun i =>
    let j := partner f g R.2 i
    !R.1.testBit i || (j == i) || (slot M i).testBit j

-- Match on the numeral before it is reused by every row of the certificate.
private def useMatrix (m : Nat) (check : Nat → Bool) : Bool :=
  match m with
  | 0 => check 0
  | n+1 => check (n+1)

private theorem useMatrix_eq (m : Nat) (check : Nat → Bool) :
    useMatrix m check = check m := by cases m <;> rfl

private def checkRows (L : List Nat) (f g c : Nat) : Bool :=
  decide ((rows L c).Pairwise agree) &&
    useMatrix (matrix L) (fun M => (rows L c).all (availableCached M f g))

private theorem available_eq (L : List Nat) (f g : Nat) (h : permOK f g = true)
    (R : Nat × Nat) : availableCached (matrix L) f g R = available L f g R := by
  unfold availableCached available
  congr 1
  have hbit (i : Nat) (hi : i ∈ List.range 13) :
      (slot (matrix L) i).testBit (partner f g R.2 i) =
        (E19StarCompletionFast.neighbors i L).testBit (partner f g R.2 i) := by
    have hpos : (R.2 + 13 - digit f i) % 13 < 13 := Nat.mod_lt _ (by decide)
    have hpart := List.all_eq_true.mp h _ (List.mem_range.mpr hpos)
    have hj : partner f g R.2 i < 13 :=
      Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hpart).1).1).2
    exact bit_matrix _ _ _ (List.mem_range.mp hi) hj
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hh i hi => hbit i hi ▸ hh i hi,fun hh i hi => (hbit i hi).symm ▸ hh i hi⟩

theorem check_eq (L : List Nat) (f g c : Nat) (h : permOK f g = true) :
    check L f g c = checkRows L f g c := by
  unfold check checkRows
  simp only [h,Bool.true_and,useMatrix_eq]
  congr 1
  exact List.all_congr rfl (fun row => (available_eq L f g h row).symm)

end E19StarPairAvailabilityFast
end

section
/- Check availability by comparing two packed masks of point pairs. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityMask

private def requireAt (f g : Nat) (R : Nat × Nat) (state i : Nat) : Nat :=
  let j := partner f g R.2 i
  if R.1.testBit i && !(j == i) then add state i (1 <<< j) else state

private def required (f g : Nat) (R : Nat × Nat) : Nat :=
  (List.range 13).foldl (requireAt f g R) 0

private theorem retains (f g : Nat) (R : Nat × Nat) (xs : List Nat) (s n : Nat)
    (hs : s.testBit n = true) :
    (xs.foldl (requireAt f g R) s).testBit n = true := by
  induction xs generalizing s with
  | nil => exact hs
  | cons i xs ih =>
    apply ih
    unfold requireAt
    dsimp only
    split
    · simp [add,hs]
    · exact hs

private theorem sets (f g : Nat) (R : Nat × Nat) (xs : List Nat) (s i : Nat)
    (hi : i ∈ xs) (hb : R.1.testBit i = true) (hne : partner f g R.2 i ≠ i) :
    (xs.foldl (requireAt f g R) s).testBit (13*i + partner f g R.2 i) = true := by
  induction xs generalizing s with
  | nil => simp at hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [List.foldl_cons]
      apply retains
      have hle : 13*i ≤ 13*i + partner f g R.2 i := Nat.le_add_right _ _
      have hpart : (partner f g R.2 i == i) = false := beq_eq_false_iff_ne.mpr hne
      simp [requireAt,hb,hpart,add,Nat.testBit_shiftLeft,hle]
    · exact ih _ hi

private theorem slot_bit (M i j : Nat) (hj : j < 13) :
    (slot M i).testBit j = M.testBit (13*i+j) := by
  have hb : (2^13-1 : Nat).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,hb,Bool.and_true]

private def requiredAll (f g : Nat) (rs : List (Nat × Nat)) : Nat :=
  rs.foldl (fun s r => s ||| required f g r) 0

private theorem or_fold_bit (xs : List (Nat × Nat)) (f g s n : Nat)
    (h : s.testBit n = true ∨ ∃ r ∈ xs, (required f g r).testBit n = true) :
    (xs.foldl (fun t r => t ||| required f g r) s).testBit n = true := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons r xs ih =>
    apply ih
    rcases h with hs | ⟨r',hr',hn⟩
    · exact Or.inl (by simp [hs])
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact Or.inl (by simp [hn])
      · exact Or.inr ⟨r',hr',hn⟩

private def packedCheck (L : List Nat) (f g c : Nat) : Bool :=
  let rs := rows L c
  decide (rs.Pairwise agree) && rs.all (fun R => Nat.blt R.2 13) &&
    useMatrix (requiredAll f g rs) (fun need => (need &&& matrix L) == need)

private theorem partner_lt (f g c i : Nat) (hf : permOK f g = true) : partner f g c i < 13 := by
  let j := (c+13-digit f i)%13
  have hj : j ∈ List.range 13 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hf j hj
  exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem packed_sound (L : List Nat) (f g c : Nat) (hf : permOK f g = true)
    (h : packedCheck L f g c = true) : check L f g c = true := by
  rw [check_eq _ _ _ _ hf, checkRows]
  have useMatrix_eq (n : Nat) (f : Nat → Bool) : useMatrix n f = f n := by
    cases n <;> rfl
  unfold packedCheck at h
  simp only [useMatrix_eq] at h ⊢
  obtain ⟨hrows,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hcolors⟩ := Bool.and_eq_true_iff.mp hrows
  have hcontain := beq_iff_eq.mp hmask
  refine Bool.and_eq_true_iff.mpr ⟨hp, List.all_eq_true.mpr ?_⟩
  intro R hR
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hcolors R hR, List.all_eq_true.mpr ?_⟩
  intro i _
  let j := partner f g R.2 i
  by_cases hnot : R.1.testBit i = true
  · by_cases he : j = i
    · simp [hnot,show partner f g R.2 i = i from he]
    · have req := sets f g R (List.range 13) 0 i ‹i ∈ List.range 13› hnot he
      have hall := or_fold_bit (rows L c) f g 0 (13*i+j) (Or.inr ⟨R,hR,req⟩)
      have hb := congrArg (fun m : Nat => m.testBit (13*i+j)) hcontain
      change ((requiredAll f g (rows L c)) &&& matrix L).testBit (13*i+j) =
        (requiredAll f g (rows L c)).testBit (13*i+j) at hb
      simp only [Nat.testBit_land,show (requiredAll f g (rows L c)).testBit (13*i+j) = true from hall,
        Bool.true_and] at hb
      have hx := (slot_bit (matrix L) i j (partner_lt f g R.2 i hf)).trans hb
      simp [hnot, show (slot (matrix L) i).testBit (partner f g R.2 i) = true from hx]
  · simp [hnot]

end E19StarPairAvailabilityMask
end

section
/- Use one bit-mask comparison per layout for large-block color availability. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityTable

private def rowMask (b : Nat) : Nat :=
  (List.range 13).foldl (fun s i => if b.testBit i then add s i 8191 else s) 0

private def partnerMask (f g c : Nat) : Nat :=
  (List.range 13).foldl (fun s i =>
    let j := partner f g c i
    if j == i then s else add s i (1 <<< j)) 0

private theorem slot_bit (M i j : Nat) (hj : j < 13) :
    (slot M i).testBit j = M.testBit (13*i+j) := by
  simp only [slot, Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true]

private theorem rowMask_bit (b i j : Nat) (hi : i < 13) (hj : j < 13)
    (hb : b.testBit i = true) : (rowMask b).testBit (13*i+j) = true := by
  have fold_bit (xs : List Nat) (state : Nat)
      (h : (slot state i).testBit j = true ∨ i ∈ xs) :
      (slot (xs.foldl (fun s k => if b.testBit k then add s k 8191 else s) state) i).testBit j = true := by
    induction xs generalizing state with
    | nil => simpa using h
    | cons k xs ih =>
      apply ih
      by_cases he : k = i
      · subst k
        have hlim : (8191 : Nat) < 2^13 := by decide
        have hbit : (8191 : Nat).testBit j = true := by
          change (2^13-1 : Nat).testBit j = true
          simp only [Nat.testBit_two_pow_sub_one, decide_eq_true hj]
        exact Or.inl (by simp [hb,slot_add _ _ _ _ hlim,hbit])
      · simp only [List.mem_cons,Ne.symm he,false_or] at h
        rcases h with h | h
        · have hlim : (8191 : Nat) < 2^13 := by decide
          exact Or.inl (by by_cases bk : b.testBit k <;> simp [bk,slot_add _ _ _ _ hlim,he,h])
        · exact Or.inr h
  rw [← slot_bit _ _ _ hj]
  exact fold_bit _ _ (Or.inr (List.mem_range.mpr hi))

private theorem partnerMask_bit (f g c i j : Nat) (hi : i < 13) (hj : j < 13)
    (he : j = partner f g c i) (hne : j ≠ i) :
    (partnerMask f g c).testBit (13*i+j) = true := by
  have fold_bit (xs : List Nat) (s : Nat)
      (h : s.testBit (13*i+j) = true ∨ i ∈ xs) :
      (xs.foldl (fun s k => let p := partner f g c k
        if p == k then s else add s k (1 <<< p)) s).testBit (13*i+j) = true := by
    induction xs generalizing s with
    | nil => simpa using h
    | cons k xs ih =>
      simp only [List.foldl_cons]
      apply ih
      by_cases hk : k = i
      · subst k
        have hle : 13*i ≤ 13*i+j := Nat.le_add_right _ _
        exact Or.inl (by simp [← he,hne,add,Nat.testBit_shiftLeft,hle])
      · simp only [List.mem_cons,Ne.symm hk,false_or] at h
        rcases h with h | h
        · exact Or.inl (by split <;> simp [add,h])
        · exact Or.inr h
  exact fold_bit _ _ (Or.inr (List.mem_range.mpr hi))

private def required (R P : Nat → Nat) (rs : List (Nat × Nat)) : Nat :=
  rs.foldl (fun s (b,c) => s ||| (R b &&& P c)) 0

private theorem or_fold_bit (xs : List (Nat × Nat)) (M P : Nat → Nat) (s n : Nat)
    (h : s.testBit n = true ∨ ∃ R ∈ xs, (M R.1 &&& P R.2).testBit n = true) :
    (xs.foldl (fun t (b,c) => t ||| (M b &&& P c)) s).testBit n = true := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons R xs ih =>
    cases R with
    | mk b c =>
      apply ih
      rcases h with hs | ⟨R',hr',hn⟩
      · exact Or.inl (by simp [hs])
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact Or.inl (by simp [Nat.testBit_or,hn])
        · exact Or.inr ⟨R',hr',hn⟩

private def verify (M P : Nat → Nat) (L : List Nat) (c : Nat) : Bool :=
  let rs := rows L c
  decide (rs.Pairwise agree) && rs.all (fun R => Nat.blt R.2 13) &&
    useMatrix (required M P rs) (fun need => (need &&& matrix L) == need)

private theorem partner_lt (f g c i : Nat) (hf : permOK f g = true) : partner f g c i < 13 := by
  let j := (c+13-digit f i)%13
  have hj : j ∈ List.range 13 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hf j hj
  exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem sound (M P : Nat → Nat) (L : List Nat) (f g c : Nat) (hf : permOK f g = true)
    (hM : ∀ b, M b = rowMask b)
    (hP : ∀ i < 13, P i = partnerMask f g i)
    (h : verify M P L c = true) : check L f g c = true := by
  rw [check_eq _ _ _ _ hf,checkRows]
  have useMatrix_eq (n : Nat) (f : Nat → Bool) : useMatrix n f = f n := by
    cases n <;> rfl
  unfold verify at h
  simp only [useMatrix_eq] at h ⊢
  obtain ⟨hrows,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hcolors⟩ := Bool.and_eq_true_iff.mp hrows
  have hcontain := beq_iff_eq.mp hmask
  refine Bool.and_eq_true_iff.mpr ⟨hp,List.all_eq_true.mpr ?_⟩
  intro R hR
  have hbound := List.all_eq_true.mp hcolors R hR
  refine Bool.and_eq_true_iff.mpr ⟨hbound,List.all_eq_true.mpr ?_⟩
  intro i hi
  let j := partner f g R.2 i
  by_cases hbit : R.1.testBit i = true
  · by_cases he : j = i
    · simp [hbit,show partner f g R.2 i = i from he]
    · have hi' := List.mem_range.mp hi
      have hj := partner_lt f g R.2 i hf
      have hr := rowMask_bit R.1 i j hi' hj hbit
      have hx := partnerMask_bit f g R.2 i j hi' hj rfl he
      have hterms : (M R.1 &&& P R.2).testBit (13*i+j) = true := by
        rw [hM, hP _ (Nat.blt_eq.mp hbound),Nat.testBit_land,hr,hx]
        rfl
      have hn := or_fold_bit (rows L c) M P 0 (13*i+j) (Or.inr ⟨R,hR,hterms⟩)
      have hsubset := congrArg (fun m : Nat => m.testBit (13*i+j)) hcontain
      simp only [Nat.testBit_land,
        show (required M P (rows L c)).testBit (13*i+j) = true from hn,Bool.true_and] at hsubset
      have hs := (slot_bit (matrix L) i j hj).trans hsubset
      simp [hbit,show (slot (matrix L) i).testBit (partner f g R.2 i) = true from hs]
  · simp [hbit]

end E19StarPairAvailabilityTable
end

section
/- Check the available point relabelings for larger star layouts. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast

namespace E19StarPointMaps128

private def maps : List (Nat × Nat) := [
  (0xcba9876543210, 0xcba9876543210),
  (0x6108bc4a57932, 0x785293c4610ba),
  (0x4850276c9b3a1, 0x5314b76ac2809),
  (0x58047ba6c1932, 0x4762b85c9103a),
  (0x8b43c75012a69, 0x8b20c716a9345),
  (0x5a3091c76b842, 0x63b8254c1a079),
  (0x90845c1a23b67, 0x725ca0189346b),
  (0x2a798036c4b51, 0x42b98a5136c07),
  (0x5316a8920b4c7, 0x1386709c2b5a4),
  (0x52a08194736cb, 0x10a6842c53b79),
  (0x1842306957cab, 0x2015b364a89c7),
  (0x1620b3c497a58, 0x682403b157ac9),
  (0x3175c2a98640b, 0x80654a392c7b1),
  (0x472b5ac360189, 0x69701b48c5a23),
  (0xa6432810795cb, 0x10c374b2a9865),
  (0x7640cb1325a89, 0x87201cb3a5469),
  (0x516c04a7293b8, 0x916305ac724b8),
  (0xcb89027a36451, 0xcb59a63124708),
  (0x910c7b2a48536, 0x975c3802416ba),
  (0x23ac98b506417, 0x96a870352bc14),
  (0x75041362ba89c, 0x4312c6b9758a),
  (0x31a684cb90527, 0x65a480927c1b3),
  (0x3847650b1ac29, 0x2530b987ac146),
  (0x1460c8392ab75, 0x823571a0b64c9),
  (0x4709ca5863b21, 0x82795b46c310a),
  (0x5a09c7312b684, 0x83b9172c0645a),
  (0xb2a3705146c98, 0x2ca1083649b57),
  (0x8407163a2c59b, 0x3051c972b648a),
  (0x1c5746a89230b, 0xb064597a823c1),
  (0x196820a54b7c3, 0x136b92a5408c7),
  (0xc43a5b6028791, 0xc7913268ba405),
  (0xc0b26845a1397, 0xca4170856293b),
  (0x1950a68c3427b, 0x508b617a342c9),
  (0x293c08ab45617, 0x956b70234ac18),
  (0x9340cba786125, 0x876c4530ab129),
  (0x9b04512876c3a, 0x2b0c54389167a),
  (0x21054abc87639, 0x5670432981cba),
  (0x4720a96b1c853, 0x35872b61c0a49),
  (0x2cb35064a8791, 0xba41326859c07),
  (0x5ac41726809b3, 0xa1b2475c90683),
  (0x735a4bc960821, 0x67952c4a8b103),
  (0xc1795384a602b, 0xc0496a38571b2),
  (0x35b8409a7621c, 0xa56943b8c217),
  (0x73c024b1956a8, 0xa6140c237b859),
  (0x13048a9b5c672, 0x357681249b0ca),
  (0x13598726ac04b, 0x3049875a1b6c2),
  (0xcb138a2570496, 0xcb718405296a3),
  (0x50bc4a7163289, 0x9a70164c8325b),
  (0xbc8a759341260, 0xbc96a81745230),
  (0x59b436c802a71, 0x6a2b517c98304),
  (0x42b7036518c9a, 0x2a013965c7b48),
  (0xb318c64702a95, 0x8c2195706b3a4),
  (0xa59c127038b46, 0x92ca360b14785),
  (0x6374029a581bc, 0x1563ac49b728),
  (0x3289b715a06c4, 0x1849a7250cb63),
  (0x73419c685ba20, 0x73285c64ab190),
  (0x852903a6c41b7, 0x4169c05b37a28),
  (0x1a58c9236b704, 0x83b7924a056c1),
  (0x1064b9735c82a, 0x380726a4951cb),
  (0x14ba638209c57, 0x2a936081b75c4),
  (0x489ca37b60251, 0x958ab641c7203),
  (0x1c69b8527430a, 0xb80974a6325c1),
  (0x7468cb03a1259, 0x87409ca1b5236),
  (0x49850b1ac7263, 0x475ba319c0268),
  (0x837106cb9245a, 0x6504ca712b398),
  (0x4205a7391cb68, 0x32850719c6b4a),
  (0x769854a1b32c, 0x3598ba76214c),
  (0x1b97c42856a30, 0x8b2a5934716c0),
  (0x8c512b496a073, 0xb735c14a60892),
  (0x91548273ab6c0, 0x134c862a957b0),
  (0x5a34c7196b28, 0x72a4063b8915c),
  (0xb945238ac0716, 0x4c5b6209a7813),
  (0x863470b159ac2, 0x1623c8b49a057),
  (0xa4c65b7830291, 0xa7c15698b4203),
  (0x5b6381c04a297, 0x6b3180ac49275),
  (0x471b58c2630a9, 0x69107b48c35a2),
  (0x168b754c39a02, 0x5923a8b7640c1),
  (0x65493702b8a1c, 0x42937cba8516),
  (0x214b5793a86c0, 0x19463728a5cb0),
  (0x62893b7a4c105, 0x3759a6c048b21),
  (0x9a85cb0736142, 0x87bca53914026),
  (0x35ca04928761b, 0xa096432b7c518),
  (0x82c05a19436b7, 0xa175c02843b69),
  (0x6b7391c0a5482, 0x6b481ac329075),
  (0xab90c76183425, 0x8bca476023159),
  (0x5824160bca793, 0x4531b27c90a86),
  (0x7a5014c3b9286, 0x64b31c0a75289),
  (0x7549b18a30c26, 0x28596c0ba4173),
  (0x60ba9843c5712, 0x4a9872c36501b),
  (0x2819c5763a4b, 0x7028a54613b9c),
  (0x25b91a604387c, 0xa79216b43c85),
  (0xb61243a70c598, 0x3c6105b2879a4),
  (0x4c87519036a2b, 0xb026a938c4175),
  (0xb74835106c2a9, 0x3c109b47a8265),
  (0x6c72043ba5891, 0xb5412ac376908),
  (0x518c3204a697b, 0x9042a13c587b6),
  (0x241b37ac05968, 0x59620713b8ca4),
  (0xa91b6c0853724, 0x79cb5284031a6),
  (0x90258a74b136c, 0x47c861952a3b),
  (0xa125b7c86439, 0x57b04638219ac),
  (0xb691a45c37028, 0x5c8a03b674192),
  (0x452c7086a39b1, 0x9142685bc3a07),
  (0x7b5492c630a18, 0x6b280c5a94713),
  (0xb947350ca8126, 0x5c4b3907a8126),
  (0xc145a726098b3, 0xc1832759a06b4),
  (0xac0632815b749, 0xb3c062941875a),
  (0xc96ba81537420, 0xc98b73a524160),
  (0x63a804571c9b2, 0x31a295c67b048),
  (0xc5a31470896b2, 0xc1a3462b79085),
  (0x1a936742b5c80, 0x24ba1783695c0),
  (0x1c645b827903a, 0xb70364a8915c2),
  (0x872c43b51690a, 0x9602cb3587a41),
  (0x69bc3850a7241, 0x9a4b73c618205),
  (0x2a48365c7109b, 0x50b19476a8c32),
  (0x932b156a874c0, 0x195c43672ba80),
  (0x5a69c27018b34, 0x82b936ac01745),
  (0x541872ac69b30, 0x5263984cb17a0),
  (0x9608ac275b431, 0x738c95b42160a),
  (0x7b096c45321a8, 0x7b190c856432a),
  (0x46810a9c57b32, 0x5276a3b4c1098),
  (0xc039b471652a8, 0xc81906437a25b),
  (0xa63b59c81472, 0x58b641a72903c),
  (0xb5416830a9c27, 0x2c43708ba6195),
  (0x6b81572340ca9, 0x2b10a7c845693),
  (0x5128c90637ba4, 0x8217935c04ab6),
  (0x6891b2ca45703, 0x685ab2c340791),
  (0x2153c69a7408b, 0x8056147a39cb2),
  (0x7c9a146b28530, 0xb59a3c6271480)]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem maps_ok : ∀ i : Fin 128, permOK maps[i.val]!.1 maps[i.val]!.2 = true := by decide +kernel

private def accept (L : List Nat) (id : Nat) : Bool :=
  let (f,g) := maps[id%128]!
  checkRows L f g (id/128)

theorem good (L : List Nat) (id : Nat) (h : accept L id = true) :
    ∃ f g c, check L f g c = true := by
  let i := id % 128
  let fg := maps[i]!
  refine ⟨fg.1,fg.2,id/128,?_⟩
  rw [check_eq _ _ _ _ (maps_ok ⟨i,Nat.mod_lt _ (by decide)⟩)]
  exact h

end E19StarPointMaps128
end

section
/- Use certified lookup tables for the pair masks shared across layouts. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityTable
open E19StarPackedColorCheck (add)

/- Certify the two smaller tables used to expand a point support into rows. -/

open E19StarPairAvailabilityTable (rowMask)
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarRowCache

private def rowLow : Lean.RArray Nat :=
  (.branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x0) (.leaf 0x1fff)) (.branch 3 (.leaf 0x3ffe000) (.leaf 0x3ffffff))) (.branch 6 (.branch 5 (.leaf 0x7ffc000000) (.leaf 0x7ffc001fff)) (.branch 7 (.leaf 0x7fffffe000) (.leaf 0x7fffffffff)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0xfff8000000000) (.leaf 0xfff8000001fff)) (.branch 11 (.leaf 0xfff8003ffe000) (.leaf 0xfff8003ffffff))) (.branch 14 (.branch 13 (.leaf 0xffffffc000000) (.leaf 0xffffffc001fff)) (.branch 15 (.leaf 0xfffffffffe000) (.leaf 0xfffffffffffff))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 0x1fff0000000000000) (.leaf 0x1fff0000000001fff)) (.branch 19 (.leaf 0x1fff0000003ffe000) (.leaf 0x1fff0000003ffffff))) (.branch 22 (.branch 21 (.leaf 0x1fff0007ffc000000) (.leaf 0x1fff0007ffc001fff)) (.branch 23 (.leaf 0x1fff0007fffffe000) (.leaf 0x1fff0007fffffffff)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 0x1ffffff8000000000) (.leaf 0x1ffffff8000001fff)) (.branch 27 (.leaf 0x1ffffff8003ffe000) (.leaf 0x1ffffff8003ffffff))) (.branch 30 (.branch 29 (.leaf 0x1fffffffffc000000) (.leaf 0x1fffffffffc001fff)) (.branch 31 (.leaf 0x1ffffffffffffe000) (.leaf 0x1ffffffffffffffff)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 0x3ffe0000000000000000) (.leaf 0x3ffe0000000000001fff)) (.branch 35 (.leaf 0x3ffe0000000003ffe000) (.leaf 0x3ffe0000000003ffffff))) (.branch 38 (.branch 37 (.leaf 0x3ffe0000007ffc000000) (.leaf 0x3ffe0000007ffc001fff)) (.branch 39 (.leaf 0x3ffe0000007fffffe000) (.leaf 0x3ffe0000007fffffffff)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 0x3ffe000fff8000000000) (.leaf 0x3ffe000fff8000001fff)) (.branch 43 (.leaf 0x3ffe000fff8003ffe000) (.leaf 0x3ffe000fff8003ffffff))) (.branch 46 (.branch 45 (.leaf 0x3ffe000ffffffc000000) (.leaf 0x3ffe000ffffffc001fff)) (.branch 47 (.leaf 0x3ffe000fffffffffe000) (.leaf 0x3ffe000fffffffffffff))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 0x3ffffff0000000000000) (.leaf 0x3ffffff0000000001fff)) (.branch 51 (.leaf 0x3ffffff0000003ffe000) (.leaf 0x3ffffff0000003ffffff))) (.branch 54 (.branch 53 (.leaf 0x3ffffff0007ffc000000) (.leaf 0x3ffffff0007ffc001fff)) (.branch 55 (.leaf 0x3ffffff0007fffffe000) (.leaf 0x3ffffff0007fffffffff)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 0x3fffffffff8000000000) (.leaf 0x3fffffffff8000001fff)) (.branch 59 (.leaf 0x3fffffffff8003ffe000) (.leaf 0x3fffffffff8003ffffff))) (.branch 62 (.branch 61 (.leaf 0x3ffffffffffffc000000) (.leaf 0x3ffffffffffffc001fff)) (.branch 63 (.leaf 0x3fffffffffffffffe000) (.leaf 0x3fffffffffffffffffff))))))) (.branch 96 (.branch 80 (.branch 72 (.branch 68 (.branch 66 (.branch 65 (.leaf 0x7ffc0000000000000000000) (.leaf 0x7ffc0000000000000001fff)) (.branch 67 (.leaf 0x7ffc0000000000003ffe000) (.leaf 0x7ffc0000000000003ffffff))) (.branch 70 (.branch 69 (.leaf 0x7ffc0000000007ffc000000) (.leaf 0x7ffc0000000007ffc001fff)) (.branch 71 (.leaf 0x7ffc0000000007fffffe000) (.leaf 0x7ffc0000000007fffffffff)))) (.branch 76 (.branch 74 (.branch 73 (.leaf 0x7ffc000000fff8000000000) (.leaf 0x7ffc000000fff8000001fff)) (.branch 75 (.leaf 0x7ffc000000fff8003ffe000) (.leaf 0x7ffc000000fff8003ffffff))) (.branch 78 (.branch 77 (.leaf 0x7ffc000000ffffffc000000) (.leaf 0x7ffc000000ffffffc001fff)) (.branch 79 (.leaf 0x7ffc000000fffffffffe000) (.leaf 0x7ffc000000fffffffffffff))))) (.branch 88 (.branch 84 (.branch 82 (.branch 81 (.leaf 0x7ffc001fff0000000000000) (.leaf 0x7ffc001fff0000000001fff)) (.branch 83 (.leaf 0x7ffc001fff0000003ffe000) (.leaf 0x7ffc001fff0000003ffffff))) (.branch 86 (.branch 85 (.leaf 0x7ffc001fff0007ffc000000) (.leaf 0x7ffc001fff0007ffc001fff)) (.branch 87 (.leaf 0x7ffc001fff0007fffffe000) (.leaf 0x7ffc001fff0007fffffffff)))) (.branch 92 (.branch 90 (.branch 89 (.leaf 0x7ffc001ffffff8000000000) (.leaf 0x7ffc001ffffff8000001fff)) (.branch 91 (.leaf 0x7ffc001ffffff8003ffe000) (.leaf 0x7ffc001ffffff8003ffffff))) (.branch 94 (.branch 93 (.leaf 0x7ffc001fffffffffc000000) (.leaf 0x7ffc001fffffffffc001fff)) (.branch 95 (.leaf 0x7ffc001ffffffffffffe000) (.leaf 0x7ffc001ffffffffffffffff)))))) (.branch 112 (.branch 104 (.branch 100 (.branch 98 (.branch 97 (.leaf 0x7fffffe0000000000000000) (.leaf 0x7fffffe0000000000001fff)) (.branch 99 (.leaf 0x7fffffe0000000003ffe000) (.leaf 0x7fffffe0000000003ffffff))) (.branch 102 (.branch 101 (.leaf 0x7fffffe0000007ffc000000) (.leaf 0x7fffffe0000007ffc001fff)) (.branch 103 (.leaf 0x7fffffe0000007fffffe000) (.leaf 0x7fffffe0000007fffffffff)))) (.branch 108 (.branch 106 (.branch 105 (.leaf 0x7fffffe000fff8000000000) (.leaf 0x7fffffe000fff8000001fff)) (.branch 107 (.leaf 0x7fffffe000fff8003ffe000) (.leaf 0x7fffffe000fff8003ffffff))) (.branch 110 (.branch 109 (.leaf 0x7fffffe000ffffffc000000) (.leaf 0x7fffffe000ffffffc001fff)) (.branch 111 (.leaf 0x7fffffe000fffffffffe000) (.leaf 0x7fffffe000fffffffffffff))))) (.branch 120 (.branch 116 (.branch 114 (.branch 113 (.leaf 0x7fffffffff0000000000000) (.leaf 0x7fffffffff0000000001fff)) (.branch 115 (.leaf 0x7fffffffff0000003ffe000) (.leaf 0x7fffffffff0000003ffffff))) (.branch 118 (.branch 117 (.leaf 0x7fffffffff0007ffc000000) (.leaf 0x7fffffffff0007ffc001fff)) (.branch 119 (.leaf 0x7fffffffff0007fffffe000) (.leaf 0x7fffffffff0007fffffffff)))) (.branch 124 (.branch 122 (.branch 121 (.leaf 0x7ffffffffffff8000000000) (.leaf 0x7ffffffffffff8000001fff)) (.branch 123 (.leaf 0x7ffffffffffff8003ffe000) (.leaf 0x7ffffffffffff8003ffffff))) (.branch 126 (.branch 125 (.leaf 0x7fffffffffffffffc000000) (.leaf 0x7fffffffffffffffc001fff)) (.branch 127 (.leaf 0x7ffffffffffffffffffe000) (.leaf 0x7ffffffffffffffffffffff))))))))

private def rowHigh : Lean.RArray Nat :=
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x0) (.leaf 0xfff80000000000000000000000)) (.branch 3 (.leaf 0x1fff00000000000000000000000000) (.leaf 0x1ffffff80000000000000000000000))) (.branch 6 (.branch 5 (.leaf 0x3ffe00000000000000000000000000000) (.leaf 0x3ffe000fff80000000000000000000000)) (.branch 7 (.leaf 0x3ffffff00000000000000000000000000) (.leaf 0x3fffffffff80000000000000000000000)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0x7ffc00000000000000000000000000000000) (.leaf 0x7ffc000000fff80000000000000000000000)) (.branch 11 (.leaf 0x7ffc001fff00000000000000000000000000) (.leaf 0x7ffc001ffffff80000000000000000000000))) (.branch 14 (.branch 13 (.leaf 0x7fffffe00000000000000000000000000000) (.leaf 0x7fffffe000fff80000000000000000000000)) (.branch 15 (.leaf 0x7fffffffff00000000000000000000000000) (.leaf 0x7ffffffffffff80000000000000000000000))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 0xfff800000000000000000000000000000000000) (.leaf 0xfff8000000000fff80000000000000000000000)) (.branch 19 (.leaf 0xfff8000001fff00000000000000000000000000) (.leaf 0xfff8000001ffffff80000000000000000000000))) (.branch 22 (.branch 21 (.leaf 0xfff8003ffe00000000000000000000000000000) (.leaf 0xfff8003ffe000fff80000000000000000000000)) (.branch 23 (.leaf 0xfff8003ffffff00000000000000000000000000) (.leaf 0xfff8003fffffffff80000000000000000000000)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 0xffffffc00000000000000000000000000000000) (.leaf 0xffffffc000000fff80000000000000000000000)) (.branch 27 (.leaf 0xffffffc001fff00000000000000000000000000) (.leaf 0xffffffc001ffffff80000000000000000000000))) (.branch 30 (.branch 29 (.leaf 0xfffffffffe00000000000000000000000000000) (.leaf 0xfffffffffe000fff80000000000000000000000)) (.branch 31 (.leaf 0xfffffffffffff00000000000000000000000000) (.leaf 0xffffffffffffffff80000000000000000000000)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 0x1fff000000000000000000000000000000000000000) (.leaf 0x1fff0000000000000fff80000000000000000000000)) (.branch 35 (.leaf 0x1fff0000000001fff00000000000000000000000000) (.leaf 0x1fff0000000001ffffff80000000000000000000000))) (.branch 38 (.branch 37 (.leaf 0x1fff0000003ffe00000000000000000000000000000) (.leaf 0x1fff0000003ffe000fff80000000000000000000000)) (.branch 39 (.leaf 0x1fff0000003ffffff00000000000000000000000000) (.leaf 0x1fff0000003fffffffff80000000000000000000000)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 0x1fff0007ffc00000000000000000000000000000000) (.leaf 0x1fff0007ffc000000fff80000000000000000000000)) (.branch 43 (.leaf 0x1fff0007ffc001fff00000000000000000000000000) (.leaf 0x1fff0007ffc001ffffff80000000000000000000000))) (.branch 46 (.branch 45 (.leaf 0x1fff0007fffffe00000000000000000000000000000) (.leaf 0x1fff0007fffffe000fff80000000000000000000000)) (.branch 47 (.leaf 0x1fff0007fffffffff00000000000000000000000000) (.leaf 0x1fff0007ffffffffffff80000000000000000000000))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 0x1ffffff800000000000000000000000000000000000) (.leaf 0x1ffffff8000000000fff80000000000000000000000)) (.branch 51 (.leaf 0x1ffffff8000001fff00000000000000000000000000) (.leaf 0x1ffffff8000001ffffff80000000000000000000000))) (.branch 54 (.branch 53 (.leaf 0x1ffffff8003ffe00000000000000000000000000000) (.leaf 0x1ffffff8003ffe000fff80000000000000000000000)) (.branch 55 (.leaf 0x1ffffff8003ffffff00000000000000000000000000) (.leaf 0x1ffffff8003fffffffff80000000000000000000000)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 0x1fffffffffc00000000000000000000000000000000) (.leaf 0x1fffffffffc000000fff80000000000000000000000)) (.branch 59 (.leaf 0x1fffffffffc001fff00000000000000000000000000) (.leaf 0x1fffffffffc001ffffff80000000000000000000000))) (.branch 62 (.branch 61 (.leaf 0x1ffffffffffffe00000000000000000000000000000) (.leaf 0x1ffffffffffffe000fff80000000000000000000000)) (.branch 63 (.leaf 0x1ffffffffffffffff00000000000000000000000000) (.leaf 0x1fffffffffffffffffff80000000000000000000000)))))))


private def get (m : Nat) : Nat := rowLow.get (m%128) ||| rowHigh.get ((m/128)%64)

set_option maxHeartbeats 2000000 in
private theorem low_correct : ∀ i : Fin 128, rowLow.get i.val = rowMask i.val := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem high_correct : ∀ i : Fin 64, rowHigh.get i.val = rowMask (i.val <<< 7) := by decide +kernel

private theorem row_slot (b i : Nat) :
    slot (rowMask b) i = if i < 13 ∧ b.testBit i = true then 8191 else 0 := by
  have fold (is : List Nat) (s : Nat) :
      slot (is.foldl (fun s j => if b.testBit j then add s j 8191 else s) s) i =
        if i ∈ is ∧ b.testBit i = true then 8191 ||| slot s i else slot s i := by
    induction is generalizing s with
    | nil => simp
    | cons j is ih =>
      change slot (List.foldl _ (if b.testBit j then add s j 8191 else s) is) i = _
      rw [ih]
      rcases eq_or_ne j i with rfl | he
      · by_cases hm : j ∈ is <;> cases hb : b.testBit j <;>
          simp [hm,hb,slot_add _ _ _ _ (by decide : (8191 : Nat) < 2^13)]
      · cases hb : b.testBit j <;>
          simp [hb,he,Ne.symm he,slot_add _ _ _ _ (by decide : (8191 : Nat) < 2^13)]
  rw [rowMask,fold]
  simp [List.mem_range,slot]

private theorem split_bits (m i : Nat) (hi : i < 13) :
    ((m%128).testBit i || (((m/128)%64) <<< 7).testBit i) = m.testBit i := by
  have hlo : (m%128).testBit i = (decide (i < 7) && m.testBit i) := by
    change (m % 2^7).testBit i = _
    rw [Nat.testBit_mod_two_pow]
  rw [hlo,Nat.testBit_shiftLeft]
  by_cases h : i < 7
  · simp [h, Nat.not_le_of_lt h]
  · have h7 : 7 ≤ i := by omega
    have hj : i - 7 < 6 := by omega
    have he : (m/128%64).testBit (i-7) = m.testBit i := by
      change ((m / 2^7) % 2^6).testBit (i-7) = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow]
      rw [show i-7+7 = i by omega]
    simp [h,h7,he]

theorem correct (m : Nat) : get m = rowMask m := by
  have hslot (i : Nat) : slot (get m) i = slot (rowMask m) i := by
    unfold get
    rw [(low_correct ⟨m%128,Nat.mod_lt _ (by decide)⟩),
      (high_correct ⟨m/128%64,Nat.mod_lt _ (by decide)⟩)]
    have ho (a b : Nat) : slot (a ||| b) i = slot a i ||| slot b i := by
      rw [slot,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]
      rfl
    rw [ho,row_slot,row_slot,row_slot]
    by_cases hi : i < 13
    · have hs := split_bits m i hi
      rw [← hs]
      simp only [Fin.val_mk,hi,true_and]
      cases (m%128).testBit i <;> cases (((m/128)%64) <<< 7).testBit i <;> decide
    · simp [hi]
  apply Nat.eq_of_testBit_eq
  intro k
  have he : 13*(k/13) + k%13 = k := by omega
  have hk : k%13 < 13 := Nat.mod_lt _ (by decide)
  simpa only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hk,Bool.and_true,he] using
      congrArg (fun n : Nat => n.testBit (k%13)) (hslot (k/13))

end E19StarRowCache

namespace E19StarPairMaskCache

private def partners : Lean.RArray Nat :=
  (.branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x1001001001001001000001001001001001001000000000400400400400400400400400400400400400200200000100100100100100000100100100100100080000080000040040040040040040040040040040020020020020000010010010010000010010010010008008000008008000004004004004004004004004002002002002002002000001001001000001001001000800800800000800800800000400400400400400400200200200200200200200200000100100000100100080080080080000080080080080000040040040040020020020020020020020020020020000010000010008008008008008000008008008008008000004004002002002002002002002002002002002002000000) (.leaf 0x80020008080020008000020080080008008020008008020000220000000108008000100002200002010000802000082002010002000000004800004080000420000220000000200080200080001200400001000100408008000200020000200002400020002100040040000100800020800004000000900020004000810000210000800800010001002200010002000001001000400080080011000400080080010000000040041000010100009000008100001008001008010000000100004004000008010010100008000100104004000010000001004010000410000800804010000401000400400400400000400101001000080000080400100008040000002000140000100042008000100040100)) (.branch 3 (.leaf 0x800800020004000220000004000040008040200008040001008000800840008000000800801000001001010020000000120000090000040004040080100004080000180000401001000020008400000020008100000010000110000400008400020020001100001008000200802000802000800002800004004200000002004000100010204000040200040000900000000810000020021001000008008010010000008008020020002000080082000000001002080080002000041000040100000010004000804000500004010004000400800020100002080080100001000201020000202000000004040008000404000040004008000040044000400010200200000000802002000030000800008008020) (.leaf 0x100100004100100000400040004000400008008040010000810010010010000110000000100002800002000000204001000080204001000200008008080200040000800240000020000080008080800200008020000220020000000080200200002004080004200002000080402000022000010000008400008010020080000201000200008041000004200040200004000008008000408000020100100400004004020000000040040100020800800040010040010100000120000100000400000004010002400004004010000042004000040100200001040200040100000200080000200081000008020004010000000210020000024008000200020800800000000802000080082000080080800080080))) (.branch 6 (.branch 5 (.leaf 0x400008400000202002002002008000020020000200100008010100000010000048000020004020040004002020000204020004000000020006000020200004002000002000080080082000006000080080080004002000200000800010080802000080001200001010008000044004008000080010080001010000001040020020000080000200200010001010080000101000100080800080020004800010010080020080004000000010010080020040002040080020000002010010000000100200020200000500020000400400040040400200800800080080200000400400000400400008008004200002200001000000080400401002004000080040004000400801000140000001004000800100400) (.leaf 0x200008400080400004080200000004000080088000080200008008000a000000002800080080002008000004000204000200200008200000808000100800100040400080400400004400000480000004040000404000044000008040010040010000140008000000100008000004020004004000820004004000804008000200200000008200200002002008000080080008008400004000c00000000200800200800204000200800040010020000400420040010000080080400400000004004040040001000040041004004000000040040200200004000080400004000020400004020004080020000200402020002000008000008400008200008000420020000000020200200020020000c000200008)) (.branch 7 (.leaf 0x8040080080000140000100200208000100000100008001001000100100000400408001001000100100010004001000100000090004001000002080100002100100002004004000202000200002002000002002008020020000000088000004008002080008002004000200041000080081000004000080080200004040000800040040080100002100800080000040040002000001000100101000002100100001001000082000084001004001000080080002000200002000080080200008020000080002080002000202020002000208000008020001002008001000008020001002008001000200040001008200001040008001000040041000000200000040200040002002000100040100040002002) (.leaf 0x8008000008080008008080000008008000048000041000004011000020001020000200010001000204000400100040000c001000400004001004001000008008000108000200002200010010100000200000202000200020004020080080000a000200000200008040000100001000040081000010001080010040100001000204000104000010040000040100200010000080080801000020001000002800004004000120002000100002002000200200004000400800204000800200400008080400400000010010080000400400040048000200004100010100200001010001000080084000000020008000000804000100204020008000200800100004020008001000200020008000011004000200010)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0x1020002000002000220002000022000200021000100020020100020020000400400040040002000002000000204000200400404000400400004200004200000820004020000044000080004080000800040004080080000040400080080008400080080000008040001000104004000000008011000000810100008000810000010000080100010100002080010002000080080200200020008100100000200200000120008000100022002000010001020020000000410000420001000040040040100100000000240040040000040040200400004000020400000220000800800080084000200080008008020000820080000088008000800080000080080000800280080000100100000100100800200) (.leaf 0x10200200000402000080202010000200000400080002010010000100410010000100100402000000100000020020020020000800800020020020020000800804001000101001001001004001000004004100000000800200042002000080008000080800200008040040040000000100010010002008100008010010002002000400400020006000400400000800020000804004000080804000800020000020000280000100100200020000040040040004040040040004000060000040008200008008000200002000202008008000208001000401000400004000000400084000040400040080080002010020000820080010000000010802000010100000802000100000100800800042000040100800)) (.branch 11 (.leaf 0x1200200000402000200002000080080200401000001040001002040000040202000201000001000040008040004040000200044008000000200001040001100100000800200800200800200800200001001000000804000000800104000800008100800008000200202000102000102000022000001100020100000001000400022002000000080080001400000800801020008000028000400400010002000010000102020000101000100200001000200000500000400100400100401000000009000040040000400800080808000400080000010001040001040002002000090001000081000100040001001000300040000400400001001000200004008008000200200000208008000204000200200) (.leaf 0x100000001008100000808000020800011000010020002000802010010000040000082000082000800040004004000100201000101004004000100200000100000208000400400008000020008400400020008200000820020000020040010040000040800040010020040040000040080080080002080080080000040002000084000204000004000008200001008001080004000400400400008010400400400000010000088000080800800000040800800000840000100200200800102000012000080001080004004000400410001000000000020200200008008008008020000020020020020400001020400010010020000100040000100041000040004040000040000240000200204000200002002))) (.branch 14 (.branch 13 (.leaf 0x200008800800002020020200000400000402008000080100008008000008100008080008008000010011000041000000000402000240002000080080200400010010040001008040008000090010001000080000200200200200002000400042000020400000020040002002000408000808000000010802002000400010000040010040010000080200200004004080004004010000400080080110000080000080100400080080080080001002002000001000020020000800800800800102000400010022000010400000010020100010004000000100204000004200004100004000104000100020020000080100100002080001001002020020000400800020020800000c0000082002000080000080) (.leaf 0x2080020000880020000200020000200802000020400400000200800800100000020800800100020200004004000202000000102004004000100001200001020040040000020000400400040040001001001001000000200401000201000004200400001200001004001000202000012000000005000002200002004010010000810000010010002800000002002010010002000082000102000010002008100008010080002000000080400000020040400040000820080000800020020200004008100100004200000804000808000004000800004008800020020002002000048000004000040100000020008000300020008000040040040040200001008080080000201000101008000000100201000)) (.branch 15 (.leaf 0x100000020001100020000040040041000040040040020001002008000408020000012000401000000010008080080000802002000088000800080000000800800420000220000200400400020200020200400000000108000000088000100040100040001080001100000001004004000020009000010010000420008000400200401000001000002004400000a00004000802001000020200400401000200001000200001020000200100008080080000004080080100004000080088004004000004020020000020020000400400024000020010010001001008002000008002010010001001000800080800000400480001001000000040040400400200008002200000100200080008002000200080100) (.leaf 0x800000082002000200200002004800004080002020000220000800000800008002000a000080020008008080080000202002000018000008000200008010002002000400040080000012002000400080010040004000800000040010024000010800010020040010010001000410000010005000400004004000010004004004000104004000004008000100008000104000101001000200021001000200004004020000100100000040400800800008400008008000008040000020020008010200020200002002020002002010000008000008002080008008080000008008000080088002000000002002010002002010002002000012002000010800800000400004000804000080800010080010400))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 0x2000100002002000008042000040002002100008020001020000000010081000080004004000210000200000100800010100800100002000500002010000401000010020100011000100004004010020000010000040100040010001000000900040010040000801000081001000001010001000010080000081000081002002000100010100002000810002000800000008008200080100100200080000080080080000080080080200002000a0000800800080080000000a0008000080010040080080002080080000840000802010000000100000008002004000500000084008002000400080010100000804100004004000004010000010010800001100008100000000400108000020400100021000) (.leaf 0x100000801002100001000081002000001000080800000040002008040008000080012000008080008010200200008000080808000100800100008008000080004000000084004000400404000010010001001080020001004020004000040005000002040000002004020008020008000200008200000002000402008000401008008000100020009000100000020008000080080100400100000004010400100010100000084000080020040800800004000008008000140004020000100020008000040008000440000808000820008000400040008040004020020040000140004008000100000100010004000800300000000110004000100800200001040000800800040000200200200200800801000)) (.branch 19 (.leaf 0x2040080080000440000800800080080402000000020008010000000810020008000800008002008002200200002004000084000082000004080000080004080000880000800800000800800008800008000400420008000220008000100004100000200000800804004000042000082004000008000001080008001040000800080010800800010010800010010080000010000000100020004100100001002100002020001004000080010040008020000800020040080008010000800800100004010800001100000110000001004000100004000040001002002040000202002000201004000008400400010000000210000400400018000200010010100000100000102002000050000020020040100) (.leaf 0x4000804000020800002000800220000002000800200800200004000800200002000802000800024000020200002010020000a0002000001000008008080200000200810010000200020000010200800010020200000801001002002000081001000080800000000200201000100000800200800201000000800900000800800100001000009000080080001002002100001008010010000400020000400000804004020000100100800000010004040080080002040000402000410004000010040010004000800004004040010004010000800040400020400002000200420040002000400000200400040002400004000840004000040802000040000040200200000400401040001000000008400400008))) (.branch 22 (.branch 21 (.leaf 0x8008000004008010001000001010001008001004001000100021000004001100000220004001000200000200000008020000a0002000020004800020080004004020000120000080400404000000001080100001010004000100010004000080080008008100000200220000820000800200800200800001000000201000200042000400102000000400100001000401000440000204004000400400020000820200000400400000800080008800800080080004000004080000080088000010040100001010100001010040001000010001000010010020008000000200220008010010000200200000002080002080001000200041002000202000040040002000000400100440000200200402000400100) (.leaf 0x100100008000080080002100100002000048000040801001000004800000400000800100804000100400004020008040000840002002020008000000804000400100020400100000420000000100100400004004004000808000400800000408000400804000400800040080000080002040002000100100004004004004000000801000400800040010801000400800040010000408008001008008001000004000004004400004080080000040400100040010400100040010000040000400084004000000100100004000c0000408000080100000004008000404100004008000044000040400040008040040040040000140000088000080100000400020400000200400820000040800000400040200)) (.branch 23 (.leaf 0x12002000100000100001002002000101000110004004000400400040040004004000400400000010010800004100800100000000800200040800204000040200010040000a0004000008001000004004080008008002000000200028002000010200010000420000420000120000400080008400001080000100008001000000400020020100020100400020000220020000200040080080080008040040080080080008040000000100008100010020002100020100010002000008000200000008001004008200008000104008000101000010400020400000401000220000001010000200400040100004000100000100840000804000010010100008040000420020040000000040048000040040400) (.leaf 0x4040000020020040000800800080084000002002004000800200400001001000100104000400800200008080080000400100200028000200400100020000010000102000800110002000800004100000004100000200000401000201000004200400002002200004020001020000020400401000004000800004020000800040202002000008008000004200004008008040010010000800004800008008000008008000100104000401000011000001010400010000000110000101000080400010040400000040000280010000020200020000008020008010000410020008000028000400020400008040400002040000200042008000200000040100010000800100000080210000040200040800080)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 0x20020040001040000120020000001000004100004400400000800200000040200080200080800200040004001008000080108000000014001000100010080008000210010001001008000004010010000200004000000080802002000020020800002020020002080000410010000040100000004100000c00040004000800082000100402000400001002100000002080001000020040200000020020200020020000240000220004000404000040040400040040000400080400000080800800010800800004000800004010000800010010010040002008002008008040008002010002000000100000000810000500010000400400040040400800200008000200000100400800808000400008008100) (.leaf 0x80008040008040080008000108000100000002002002008001001000000040048001001002000040040000080080001000200800801000008200001008001000210010010010000100020008100000020008200004000400082002000104000100004400004080000000800001000080011000002004800080004010002000804000044000200200000800000400440000400408000028000000008008008000408008008020000401000400004005000400008008000000200204004000040010080080000880080001001040010000000802002000010002010000410000010000022000400020400001010400002000000410002000400010011000002020000000202000220002000080080202000200)) (.branch 27 (.leaf 0x2020020000040400020402000001000020040001004000080400010084000010400080010000080010000100020800800800800000001002002100001020000001000020021000002008000408020020002000404000044000080020000880020000040000080080800010100000010040040100000810000800030000020004020002000001001002002020001001002004000200200000a002000040040004004000400400008000080000400040400008001040008080001000020020200080010080001080200080000210000201000000040100040002000500040000040000042000040400400004008400000002000102008000014000100010800800080080000800000040080020800080020040) (.leaf 0x8008000020008001000000802002020008000801000200800002800010001200010000100001000102000040100020020000900020020040000020000800020200004001004200004004000204000204001000000400000400020020000800100020800010100010020004010040040004004010000000024000020001001000402008000400108000000012000400100010400004010000200050000080084000080080200000040000220020000400400008400400000002002200008000000200800020080080800080080200000220000208000020108000000004008002100008002004020001000200800000801000000a0000100100010010080004001000010000810000800800010804001000010))) (.branch 30 (.branch 29 (.leaf 0x100108008000200000020200004020004100100002000001001001001002000004004004004000100100400020000020200200002004400004020002020000400400800020800004400400000420004000400002000080012000000004000400480004010000400400400080010002002400000080000090002002000081000401000400002000401000081002000000400080200080001000600080001001000000040041000400004200200008000200088000200200004000200080004040000201040001001000001004000004004200000000804001000040204001000200004800004040000400800800000800200800200800800000c000008800800008010001010000108001000008100000008) (.leaf 0x80008000020040001040000820080000801008000200400040001400002200040000202000200001002002000010080080008008000010000040010040010400080000c0000088000010040040000080010080000400104001004001000020002000020400100002020000220000020100010000100000a00010020000800800800800040040800800800040040000200200000200000010100002020100020200000400410002000011000021000000008001000408020001000410000800010080000800000480000800100810000100400000800800002020020002002000200202000008008100020100100000500000820000800010000400010002008001004000800000044008000801002000040)) (.branch 31 (.leaf 0x20004000802000400080020002004000400800080000001001000102000802000800011001000010100020008000401000020008001000020020400000800840010002040010000002000008008001008008001000200004001004001000040010040010000600000400410010000000080008002004080400004008002000100200000010004010020020200010100010004000800010080020040004800040080020004000010001000100004009000020020100000000108000104004004000040040040040040040000080000040040081000101000080080100000200800800080080200000020200040200000440000400060000400000400040001001080080000800800100000800800101001000) (.leaf 0x800800002002000002002000022002000008008020000100100000201000100021000040040100200020100002100004001004001000002000004001004001002000200000040080080100102000080080200040000204000402002004000000008400000808200000804000040040200044000008200000040008040040000042000800202000800200004000804000000840002000200008012000010004200010004010000008000200200400000400001200200000100200201000100200010040008008000200040008008010000010010010400040400000800240000800800010000800200400008002400010010000800080808002000080000008000080080000101000081000048000040080100)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 0x1008000804000400000204008000200400801000080001010000180010000200000200009000008100200200000008008000100040008008100040008008008020000420000400108000400100400001001000000201000400800010020801000400000020200010004000040080020004000040040004004080020040010002010000402000400001001000000800801001000100001001000080020080020000900000800040040100200080010002000a00080100010000002000800020008002010040040000000810000820008002000000100100002100100000200800800022000200020400400400400001004004000100021000100000020020004010000001000110020001004000004100004) (.leaf 0x40200200020020000840000040800008000040008400400010000001010000041000008010010040008020000400101001020001001000010000010400100000210000201010000021000000010010200020200000410000210000800800080080000200400000200200400800200800008800000800200400000400408000400800000008010040800040400000410000408008000008000010010040040000400410010000400400000400008010010400000400810010000808000400010004200010200000000800810000800810004000400008200200400000200800800800808000000200400008010400000400400810000808000400400000020008010000400000410020008000400004400004)) (.branch 35 (.leaf 0x8008000040200200002000800240000002000800200010040040080000080000840040000040810000040010040008020020020020040000088010000080000400008000c0000800000800008008800008008080010000080000210000200200008200001008001080004010010000200084000000200080001001000100101000000020040080021000080020040000120000100000020020004010020008020008010020020004000100020800800001004008008100004020000001000100800200800200000401100000001000040040400020200080001200080000100800820000001000100002080020001000480020000000100101000402000400020400000000400120000100010100400100010) (.leaf 0x2040001004001040000044001000001002000040020100100001000400060000021000400000020040020000800100400020000200200008400800008100080000080004004000200080200080002000802000800400080800000020080020800080020400020080040040000200020200020200004200020004020000000040400080200200200200400001080001000040000000100800200800200001000500000400401000400200040800800004001000200000140004001000100080400004004400010010000080000044004000040020400040400000400040000800820000020020400200002040000600040000200200000200202000400200020000200002000220002000080080200002002))) (.branch 38 (.branch 37 (.leaf 0x80020008001001080020008001001000000002002000820008000400420008000000010400400010800004000208000000108000200204000004100004200001001000084004000200000201001000001001080000400400400040000200200002400400400040002010000100110000010000002010010100100010002004004000044004000002010004010004040000002000041001001001000010004001010004001040000000000010400040400004001040000104001010000104004000004040010001040010000000041004000041000001000040010040010000100200200010100010040400400000410010000140000080000080100400040010000002000100140010002000020020100100) (.leaf 0x4001040001040000080000200201004001000080400400010002000810000042000800000002040002010000200408008000210000040200040400000200000440040002000102000008000008100008400008000000801000080200041000200800040080000200200088000048000000080020080020001001040080010000110000200200200200002000900002000800000200200008008008000004200200004008008008002000800002000800002008008000100102000100100040200020001020200020000220040000000201000080008200200000808008080000000028000800020200000004004200000200200044004000200200040080020008000000180020008000080080008008100)) (.branch 39 (.leaf 0x10040000400400440000000110000100400400400001000010000802010002000040008800041000008002080080000200000200200200202000200000800800801000001000400021000401000001800020001004000100402002000044000000400040000500000408000200040208000010002200000200010040002000800080080000004080080800000880080000804004000400024000100100400000401001020000000400000800100002800010100010000400100400102000008080200080200080002080002000000040048000200400020400004200000220004000080080200001001000100100000400100400400400400000400100400000c00002000800000100042000800100040800) (.leaf 0x80020002002000280020000002002000004200004010040000008040008000090000008008080008008000001000201000100020101000101000100200020040040040040000200400400004200004004000004000100100100000800800080080008008100100100002000000200010100022000100200020000400410004000080800204000800200004000804080000800000100100100400400002000900100100000002000804000404000010001400000000400410000400401000010080400400020001020080000000041010000042002000001001000002000800202000800201001000008200020200001000020000400401008000004004010000840000840001000081010000000800080800)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 0x400010400000400400080210000000200400400080080001002000180000200000022000201000020100200200000000400400800800008400400002002008000401008001008000001000021000020000c00000800120020001000001000080080002002002002100000404000040004000080008080000c00008040000801000000010100008009000100002002008008010001000020040010003000008000008040010020002002000008102000008008100000808008000800008000100020100010020100020100010020000000010010010080200200020020080000800800050000040000000080010040040080000110000080010080100010010100001100002000100042010000001000100040) (.leaf 0x4000840010040010000800800020004000020800000004004000200401001004004000400002200002000440008040000008000020040010040010020400002004000100100400084000402000080100100000020020020020000800800010000001001010001001002000200080010010082000080000200080010010010002010000082000000001001080000800801001000100200008000008002008200008100008002008001000400040081000400080000840000080800000080100008400400000801000100000400401008000800200000040004004200040000084004000020020080004004000040040000100400400400404004000100800800002004004000804004000802000000002002)) (.branch 43 (.leaf 0x400080008200200000c0000088000000080800080100002010100000810000080020802000080020000004000000100200200400020404000200200020100001010000000090000400400004009000008080004080080000801000001000004800002002002002004008000100800018000040800000040000900000810000000042002000010010020020000410010040000400080800080080004800000080080000180004000100020008020080080080080002002020000020008000401001000000000c00002000802000800040040800004040100008100000800840008000800800004000800040800002004000240004000002000008200008020100001100004000004020000080081000002002) (.leaf 0x800808008000020008080080800800000020008004000040000400084000400002080001001002040020020000400010004008400008008000008010004002000040010042000008000000440008040010000400200040040002004000000a00040040004000802001000200003000004200002000402004000400002001000001000002020020000100400080402000080100080100002002100002080002000002002000004004002010002010000010000110000012000102000010008080010080001010000101008000100004004000000480080008008000800800000010004010004400000004008000808000024000800010010000820000800400100800000400080400800080000c001000008))) (.branch 46 (.branch 45 (.leaf 0x200200020200200000a0020000022000000020080040040004000240040000024000020000020200020010000408000200048010000040000040200400040020000402000420000082000000400080400000400400200804000004000100020100800020000600000400208000048000040000040040000840200040000800400000040008080080080080400000440000408004000010084000100100000000880000400400810008008000800800040001040000800800800801000000009001000008000001000401001008001000408000000010001010000802000410002010000400801000800020800020000820000820000800010800000010008040000008001040008000021008000008008020) (.leaf 0x1100020100000220000400000400020020201000008040004004040000084004008000000002080002080010000080001010001000010010002010010002020002000100120000400402000010010100100000008020020000100048000080080001100040000001001000080800010040010801000000040010080010010000010000080004010002002080010002002004000040400020000020001400002020002020040001008008000020200200008000000208020000080080200200010002080000080200001001000090000082000000010010010020020000410010010000400008008008001100100004000000404000040408000041000008008040000440001000041008008000000400040)) (.branch 47 (.leaf 0x8200200000400402002000200208000400400000000002010010010010000040010022000020040010200200000200801000101000000800100001200001010000008000048010000080010080002010002040000204000400400084000004400400080000200004008000080020048000000040040004004040080020000402000200002000004004200400000204004000200020100020100100100100002100002020000020000200008800800002008000200008000200202008000020080080008000000480080000108020000100400800008000800004004000804004000808000008008080200004200000200480000080004000400080200400020400010002010020002000010000008008010) (.leaf 0x40100008100000200240008000000008200200008008100100000002000802000808000008002008002000010020020000410000080008400080002002008020000100002020002000020008010010020008100000800102000020002000080080004800004100020000201000020020040001000010010040200020020000800200020200010002200800200000010020002010010000200040040002200040040000400402000002000800042000800020020001040001000000020022000022000100100004000200404020000400000200200008100004100200000200000044008000200040002020004001010010000020000044001000042000002000001004000100400404000400401002000100))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 0x8000804000808008000800804008000800000800000800004000800800080084000800800080080800200200000400080800000080800008080400008080000020000420000080100008008100400080008008020002000060000080102000100000080000800840002010010000000008012000010010000810000808010002010000202000010200000001010001000080082000021001002000001000001001001001020001000020400100200200400100001000101000020000100400040000002020400020000140000100102000100040040100040100040000240040000000010200010040004001004000004004040004000014001000010004004020004000220000404000404004000200000) (.leaf 0x208000040408000000040400040002002200040004000200200020104000000100200200000220000200000020400400008400400004001004001008020004000100004000100100002000500000202000200401000200010001000004200002002004010000020020041001000100100000404004000140000000100400004008020004000002000220002004008000204000020000001000401004004000120001000101000400040010020002000120040010002000000008008100200000a000040008001040000008000041008000040010100200200010100010000100200210000100001001000080001080002000402000020401000000020020100002100000400100060000002000400100040)) (.branch 51 (.leaf 0x8000804004000400100004004008000400100800100000820100020000200400400008200000800008010001000404000044010000000009000400008040004020000020000040400404000010010000840000800002000040200080102000100200080000800840004000800041001004000020800020001001040000020020000080020100000100008008080020000080080200801001000040800002040200000102000000101000000100003000008100000808000100800102000020040040002040040000240040000020002000201000201000004200000800200080004000800200080002004040000002040000400082000404000082000002200200008000000088000100040100042000080) (.leaf 0x400001400008001000008000021000020021000020008080000880000000040400408000008800008040040004000200440000800804000010400010200000000008010010000088000008020004020080004008000400080800200020040000800200040400020080000101001001001001001000010010000400100000408000000018000080020008080020008000200210000400080200010100100200400000280010000000200802002000004001800004000804000000804001000008040010000020001020000240010001000208000100200000010200000500010000200200010400011001000008020001020000200008001000200004004008002040000240001000081000008002000080200))) (.branch 54 (.branch 53 (.leaf 0x8002000400400048002000400400001040001000008000041000008001000004004004004004004040000800001000021000010010800010010020000080084000020104000010040040100000210000020000200040080800800040000840001080001040000000800000200008008000a000040040001080080001008010002010000202000004200000800000800804000800100200000004004010002200010100002004004000401000021000010000400000410020000040400040008010080002040040080001001000010002008002002000001008000004000804008000800020021000004400400020004020000004000080010084000010010004000820020000200040010004000200800040) (.leaf 0x20004001000101020001004001000008008100008002040040000101001000048002000040100000080080080080000800100040800000100040000800900100004000400804000800004400004004000004008000800100000088000004004800080100004004000208002008002000040004000040000600004000404000000010404000400020020001000401000410000020800010010020800000002020002010010020000020020080200200000002080000102020020000100100400080001400001080100000100001000101000100002008001020020100000800808000001002000010002000008000800100808000810000802000100400010400008000000108010000080080004100004)) (.branch 55 (.leaf 0x2000080006000040010040010080000100000104002000802000800004000402000402004000400000400200800800020000a0002000000020020001080001000808002000200008002000004004200800004004002000200200040100200202000100200200040000000080800041001000020008800000020008040080000000021000081000004020020080000800804020010010000080000100100000802080002000100100800400000800800004008400000408000084000400080040100000080010080100010000240000200010010008010080002000480000000800810002008000400200002002008200000000408000020402002000020010080008000280000200088010000000200080200) (.leaf 0x10080008001080000080008010001000008008080200008200000400100000208000200004400100004200200004008008000104000010000100001010001000404000800800020044000800800000040400020020000800020000800800008002800002002008002000090010000400040080400080001040000001080002000000020080012000001004080004010020001000100021001000000040040001000300001020000200041000005000020008002020008002040000004000800004100002800100000800000400400802004000080100008000010100010080000108000100008008000008002000402000201001002008002000200400040002040010040010040000200200012000010000)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 0x8000810010001010010000001008000008008800040008040040000140000088000000004080100004100000100000201000021000040008040200008020000800800084004000200080200080800800000080010004000800210004000008800200000000408000400810010000020008020000004800020004020008000080080080200080000200080000480080080000400801000400001000400800004004000400400040042000080002000008002000400480008002000400400000008008001040040004004000400408008001000004080100010100002080010002000040000044000040200008200000800200440008000400800200000800800000801000002002000020041000040800020) (.leaf 0x80200010002002010200010000080010002002004004000020020000010010020020000080020080020200004000020002200020000200042000204000040400100000c0010000020020040040000020020080000400400800040800800040800040400400040000000800000801001000020800001800020000400401010001010000040011000001000000840010000801000022000012000020000010010020000400410020000200020400100400100000200000800820000020020200040010000000801200000240010001000200800000800800002008002000208002000022000200020004001040004008040008000204000200004001000100010080080100000080210000040200040000080)) (.branch 59 (.leaf 0x100004000000900001000401000404000800002002000840002004040000084000042000000040080800020000220020000220000200200000200002002200000808001000400008000011000400001800010001004000200080000010044000020020040200080010020001020000200400401000200001001001001000000408008000010010002008000400008010010002004000100044000080000080000900040000080800080201000401000400002000600000800802000000400010080002008008010010080008008000010002000000004080080080080000400400040400404000041001000002000404001000004001000022000020400008000010010000210010000020048000040200020) (.leaf 0x400020400004000000420004000040400040002002100000402100000101001000082000080000100400002020000400820000020200200802000400000020008000200000101001008000004010010100200004000100008008000200010040200040002002010100008002000100008002000008002000900008002000800080400400040040000400400040040000180000110010000008100008020100020000400008000408000800080400002400800002000080002000080082000100010004100100004000100004000050004000040000800800001002000800100800802000801000100020200040200008040008000120000020100020000004004008010000110000088000004004000080100))) (.branch 62 (.branch 61 (.leaf 0x8008000200010004200000800200010004000800200200200008000000a0020000080010080800010080004000800101000200800801004000200800000100000400100404004000100020000100400020400100000000408008000200010004200004400004010004004008000408000004000010400000810000400400800100401000201000000200400002002100000080080021000000041000004010010040000204000220000082002000004040000840002002080000004000801000000081000008002080000208002000020200020080080010040000840080080010000080080800000200010001001200002000002010000011001000010400001400000208008000400080400000081000200) (.leaf 0x100001000000900000400400020400400801000020000800008002000100108002000040040100100800080020000880020000400000400010800010000800810000100200080010000040040040040200080100001010000810000010010010801000000010010010020002020001001002000040040001001001001000001000200020008200201000004200004000020008000104004000000020001001001020100001001001000040200400100400100200000000100140000100100100020002010020000020100010020000040042000000008200200002002000100102002008000100100004020040010000840010020000000010804000010800800004001002002002002004001000004000004)) (.branch 63 (.leaf 0x2100000100004000404000020040400042000020400400000402000001001002000040040002400002008080080000202002000108000100002200000002000800201000200200000009000200200800200008000800000100800010080800004080800100004010002000800101001000006000800000100000400404004000080400404000400400000000400480000400401000080800040801000001001040080001001000000100200200002002200200001100001000002002000008400020000400000804004020000100100808000800100001800008100000408000080000400081000000010100100000802000402010000400800004004400000c00000400800200000200200800200400800) (.leaf 0x400000c00001001002002000081001000080000800004001000200204004000400400004001000200200000808000400000800208000800200002400800002040010002040010000002000040040004004000400400000804000024000100020100800020000800820000082000200040042000004000200040040004080000100400800200008800200400002002100008000000800000100400400008800100000408000080400081002002000021000001000401020001000001000400080020000080000880000800280020000800200800200004008010001200000010000048001004000040040200001200008000108040000080000081000100800800080080000000200400020400010200010020))))))) (.branch 96 (.branch 80 (.branch 72 (.branch 68 (.branch 66 (.branch 65 (.leaf 0x400800080400400000400400800000c000800008400400000800101000080001000040040800080100002080080000800040080200200802000080000040040008000440000208000008000200400001001008010000108008010000040040002040040000100002002000102000802000802000010010000900000800000800000400010200200400800000400800810000400020080100010004040040100000080010004020000101000005000004010000810100000004000804000000400020008400000400800220008000800200401000081000000002002080000202002000200008008100020000040040100000420000040400008040008002000820008000020008000100040100042000800) (.leaf 0x1080002010080010000800800042000040001000040008000800200840000028000800000800200020000800210000010000800800080080008008800200040008001040000108000011000002100000010002000000100040800040080800010080010040100040002008001008000001002000004001000404001000420020000020080080010000080080010000120000100200401001000002004400000200000204000202004000004000010080080004000204010000080080200040040080004001008080008040040004001000000010800800080080000200800100000810000100200200008008008200000000208008008000200004004020002000000204000104020000080082000100200)) (.branch 67 (.leaf 0x1040000000804040004000040080080800041000004010010000200210010000100104000200200000008000804000800080004008000800002800080002040000200240000200400400004200000200200004010000800080030000020000010800010020080020040040000200080008008008000200080008008008010000030000100020020002100020020000002020001000080008000041000008040008080000100108000400100020200200000c00100000420000400000800020800040800000002000240000102020000100200008200200200200004000804000000800018000010020000080020080020001001020000040040004004000200200008008008008000080010010080010010) (.leaf 0x800800000802000101000101002000000100800100002000408008000008008000020040042000020400100020100000120000100200200000100001100001004000000081000080101004000100002080002080020000204020004000000020002002020200002002000410010000010100008020100020400000008010000400400040800800080080400400000240000000201002000002000011000001001000210001001000200020040080008010000800080010040008020000800200040400400040040200000040000100100010010000100008010000900000110000108000100800100002002008000008000408000208000200402002000100020020001100020020000200201000008008000))) (.branch 70 (.branch 69 (.leaf 0x40002000810000810040000020000802000800020000800002000801000100041002000800100040800040010000001040010000101000100008008000800840000802040000040002000010002800010040002000401000040040100040001000100040400040040040040002000102000080002080100000000400402002000042002000102000100004001004001040000000100100020100002002100000100100020002002000202002000002000008001200008000101000102000000100100100100100100000200400400020200020008002008000001008008000800808001008002000020100010001100000100410020000401000000100400100400100008008000800800020008000020008) (.leaf 0x2000401002002000081002000080400000000200204000400080400104000400100400000480000000420020000000020200200020020000400420000400400021001001001000040040001000400001000420000020200080000001002200080000800802020001000040010100020001100000220000040010001000200040800800040002040000200040002000010200010000200000a000020020004020020004000100108001000100008003000000004100004000200208002000200200010002000200200000100210000202000100010000010004010000210000110004010000100200800001800004000800200000204000200800201000200001040200040000400100200200400101000000)) (.branch 71 (.leaf 0x80020000802000180020000082000000080800100002002004000102000002004000012002000010100100000100002000200082000080080200080000800802010004000210004000010006000200000010004000110000110000000080080080080001100001100002000080001001000006000008002008002080004000200400100000008080080400100200000108000110010000008008040008002040000008002008008001000400100041000400100040000100200200000101000010011000040040002000202010010000200000008800800040001040000100000200201008000100040010080001080000200040010000011000200010000000880080001001000201001000200008008800) (.leaf 0x2040010000802040010002000080080802000000004040000800140001001000020004000800020100004000400100001000081000044000040080400100000000810010000080010010040040800080010010002000800001000011000022000800020000800810040040001001001001000020000020001001000100101000401000011000001000400001000201010000200080000010020100100010010000220080010000200010200020020000001200000820020000801010001000010021000001002000000120002010001000101000003000010002002000410002002000400002000100200010200002100000090002000020000020080100200200008100001008001000020000004020004)))) (.branch 76 (.branch 74 (.branch 73 (.leaf 0x200000002200001000100800801002000004100004200004200010010001001000044000004040000004000440010040010000080020040000040080020400004040040000400020080004000400080001001020008000080400000208000010200400001010001080000100804004000400400010800000810000100000801001000000008009001000008008000800808008000080020008080080010080080010000080020008000080200080100004100200080000280004000200000000010100002004100002000102004010002000100400010002020400000220000000110000102000201001000020001000002020002000100101000004004010080001001080000000040050001001000040040) (.leaf 0x4010002000004000084010000022004000020080000810000010010000210000100100200004004800002040008040000008000100020102000020000800880010080000410000000020004400002020002004008000000080080108000004010100010080080004000000400400010020008010400400010020008010000080080400040004040400040000040080080004000400011001000010040040400000810000800010000400040400100400100400000400140000000400101001001001000040040000400000400400020400020400100010001400100002002010000080081000001001000002008000401000008001000012000400010010001000408002000208002010000000201000400)) (.branch 75 (.leaf 0x104000000040104000080080100002002040100020000820001001000020000800000820000400400800000800100008010004800004100004010004008000200001001000100100004000a000040000808000820000400120000200008008200000400100008008000200081000100201000200001100000200080001002002000200002002000001200001000401000401000400010200010010010200400010010010000010000402002000100002100400002002000080002000084004000010020000001002020002010001000010010020020002020000400020000220020000202000400004200080200080002000202000100100204000000100002000401100002002000000021002000020400) (.leaf 0x80080080080080080000100040000008100040008400400000400400800200000010800200400400010004001000102000000402000404001000002002100020002004000020004000012000010010000810000800020020000040080020004020020080020040004000400100200010100100100100200400100000010000800801000401000400800800001000001000080088002008002000008002008002008002008002000000040010020020040000840000020020040010000800200004040100100000200040000100100100104000800100000800000900000800200040800200800040004000002002000201001001001002002004000200001008010004008008010004008000010000011000))) (.branch 78 (.branch 77 (.leaf 0x200000010200008008010000040080080004040004002020002000202020002000002000006000200004002008000101000400008001000402000002002100080001080000000020400400011000002010002020010000080080090000080000010080010080080080040040000400080010004020400020080000010004002000042002000082000001080000000800840001000800200020400400002800200000200020002000200101000021000004010000810100020004000800000008010000080004080004004000104010000108000000010100020100000820000800810000800008008004400400004000000800200044000800204000040020080020000280020000220000040200040000200) (.leaf 0x40002020020040000040080022000080020040400400010002000410000202000200400004004000100000100000102002000040040004040040100004020040040001020000201000200000002000802000802008000000028000010022000004020004010020000100802000102000100100800100000400100000401000040200020000003000200002002020040002000020400010000040010400040010000400410020000100008100010002002100000100010002002008000020040002080020080020000240000020000202000800008010800000401002002010001008000000400010200002200002000000100042010002000100040080004080080000480000000200204000400002002)) (.branch 79 (.leaf 0x10100002100008008000800810002000000002002020004010000100210020000084000080200000100002008000400100000408000400006000400100004010000808000008010000008010004800010004008000404000000200204000008200200000c00008000808000100400408000004400400000000900000804010002010000042000004010000010040000104000100404004000200002200000400001001000100102000000100004008002008002100008002008002004004004000004100100010010000100200000204000100004000200200004001000400104001000400104000004001008008008000008008008000040044001000200001010200000800210000200200800201000000) (.leaf 0x100040200200002000500040000102000100400008800200800200000802000402000000400808000040800800002010001010000140001002000100000200040002000a0000004000020002020200080002080080000080100010100010100000100010080010000200040100800080800004000080100200004040000080200800100000800008100200008000180000100101000100001000040040100000900000800040040800000800800004800008008000200084000200080100010000040001000440100000400410001000400800004040800002002040000082002000004000080800008800000410010000000400408000010010400040040000402002040040002002000020020000400))))) (.branch 88 (.branch 84 (.branch 82 (.branch 81 (.leaf 0x10000800804004000204004010000000200800800000801002000800001001000022000801000020800001008000100002002008000080080005000004100008010000200090000008000004010010200080004010004001000210004001000008200000808000000804000002000012004000040040001001001001010020020000800020080800008080000008020000080080004004000100010020100020000210000100100204000104000200200004000900000404000400800000100020000080001080002100002020000021000020020400020400004000400120004020000000400100400002004400000201000200001004000202000200002008080080000400080000108000100402000080) (.leaf 0x40004040004040000840004000804000000002002008001000000200080200400408000201000200080002000000108008000080020080082000080020100000808010010000808000800020004020800004000080080001000020100001000008100001008001020004000800200000044000002800200040000400402000000040080200010040200040000480010040000400401000020041000002000400040000120002000100022002000010080080004000004010000060000040800004100004800100001000200001004000204001000401000400008000200408000200200400000200002040010020000420040010000080000080402000200008000a00000002002000028000020020800020)) (.branch 83 (.leaf 0x1004008008000014000008011000010000008010000400800000020020100100800000c000200200008200200000204000004000200200010002010200002008000104000800204008000800200004004000100020000200820000080010004800000080200010004020004020000014000000008002004004008002010000080200010020100040100040200000020080010001000080020400401000008000008080020000040040200000400020400000802200020002000080080800000100020008001001100000120008001001000100004400008400020020000000200088000200084000008400400010004001010004001000028000020000100001010000100000410000200200400005000004) (.leaf 0x400020200200400008008000120000080080100040080008002000804000080004040008002000800010080200200020020080000800800010000008008400000000c0000400020080400080004004020080000100802000100402000400004800100000004100004004000400044004000004400000000440004000400800040400000040010400800040010000140000100804004000004000004800002000402004000404008008000040100002100002000840002000802000000080020200020200000400820080020000800000400400008002020400000020000080200208002000080004200000200001002000082000081000084000080400000c00002000402002000002000010400010800))) (.branch 86 (.branch 85 (.leaf 0x2010002020020000080010000042000042000080010080000480000000100030000040040100400020080020002080020000100042000008100040008000020000010010020000020040040040040000820000880080004000204000100008100200000800008000800010010000800080800040040080001001000100110000210000200200200200000a00000000200200800200800000004080800080001200000201000204000800200040008001800200001040001008000001000200004100008002100200000200008002000204000004008040001002002040000002002008001004000008008000808000400000808000808008000400800008001001000002002002002000018001001000010) (.leaf 0x4100002100002000000402000402004000002002040000400400400440000400400000400400400400000080080004000084000080080080080001080001040010000240010000010010000010010200010010000102002000000042002000010002010040002100020000420000010400400008002400000008002010004000402002004000080080400001000401000400000800080008400400010800001010080001000008000100010000080001010080010100000200210001000100000200010200002000300010002000040040200020008040010000000440010000060008000400040004080008002008080008000048002000004000040800800008000401000200008001000008200400008)) (.branch 87 (.leaf 0x400002400008001000108000101000102000100000040040000201040040000000021000010010020200008040000040000200020108000100200002002020000804004000200044004000004000200800040004010000800800050000000020800800020000440000410000000090000008080004080004004080004008001000101000009000009000000000900008000808000200021001000100100000801200000001020000808008000100100020100100020000100100000100100040004020020002010010020020040002000004000008800800002000002002002002000022008000020000080004040040080000200400404000200004004001010000800004000404010000040400040801000) (.leaf 0x800800010002008008010000042000020020040000200000600000200400800200800200400000200400004000000104000104000020044000040100020100000440040000200000400400010002200010400002008000800000080208000020200800020080000200200400080201001000004008000200400008080004000101000020100101000100100000000300020000202000080400002000400010010000480000080400080200020020080001008080200008020020000001001000400009000400000800000100400408000800100100040100000900000100040000100040100040800000200010200002000800090002000800010010080001020080080000200220000200200000200201000)))) (.branch 92 (.branch 90 (.branch 89 (.leaf 0x8000800202002002002008000020020800200004100100000200080800080800004000080200080010040001040000080030000021000000020080020004010000000410000020044000400040000820000800104008008000104000000010100010000800900000100102000002000040040040040000500100000420020000800800800800001000001000401000401000200080020200000200001000600080020001000404000204000008080080200000400800808000400001000080011000002000002080002010002000010010400002040004400000840000800804000800002000100002010010001100010010000021000002000020004000000404004000404004000020404000020400) (.leaf 0x80002000800200880000800800000802000800200000840001000440000000200020201000400020800001080080008008000020000040008041000008020020002010010020000040012000010010040010000040000840000400800800020400800020000400000401001001000100009001001000100000800000808000400040010200010040200040400000010040010000800080020008000010800000410080020008000400020000400010400020020000800110000820000100040800000800010000800210000240000200800202002000020000004001000420004001000400008008400080008400008080008000008000010010010010000000810010000210010000200200020020200800)) (.branch 91 (.leaf 0x80001040001040080000000020041000041000020100010004100004004010004000010010010010000001000000108008000400100400100005000004100000401000000800080010040801000040080400010004000402000020022004000008000400008020020040040004004000200000200002004004000202000200402000040402000400020020400000040000080080100200010000020004000a00020100004010000800000008100008008001100002002008008001008000801001000002800010010000800080800002000080080100010020000100020080010000020020020020002200004200004001000204001004000200002000400002400002000100400080002000402000080100) (.leaf 0x4000004000080001001080000800800800801001000080010080002010000480010080000010002000400020200002000a0000400100400102000000200080000008000080800088000040800004040080004080004010000810000000024000800001001020001001000110010000040400400000010010000440100000400040200040800800000002004200004040002040000400080800200800200000c00000880000800000808008000200000010200008008010000200200020020020100400400004004100000204004020000200000400004000008400001000400088001000404000080100001008002008100008000008002000010011000200010002200000202002010000002000004200004))) (.branch 94 (.branch 93 (.leaf 0x4000104000200200000804100004000000080080801000000021000004001000400120004001000400100020002002008000008008000208020000202002000200004040000a0004000100100010010400080000000002000801000101002000800100001000401000400810010000200010020002200800020000010002000084000014000200200004004000004004080010001000080020004041000000040000480020000404000200800100008800008100200008000088000000084004000000040000800840001001000100100800800004020200200001000000800120000801000104000008002004000008002008002000024008002000020040040040001040040040000000041000040002002) (.leaf 0x40040080080000140040000100000100008008100010100100010010000400050000400000002040002002020001000220000000010011002000200010010000000404001000204001000004200002400002004000202000000400800802000400004000804200000800080802000082000010020800020080010000080008000100048000000080080008008100040000080090010000200008008020200020001001008008000000100010080002040004040080100004000010002000400004010000010400000810000110000800104001000401000400002000400000200042000200400040200000001004200000101001004000040041000100004008000410000210000200008000204000200400)) (.branch 95 (.leaf 0x8000200208000020008002200200020008002000400001000020101000008100000c000080200008020004004000200420004004000400000200000800808001010010000040088000001000080000840000820000100060000040000020020020020040100040000080102000082000100100002000080100002080004008008000404000400000002000800202000800210010000100100010001100100000810000800001000200040040000080080000600040040000080080400080200004001020200020000880000800004001000008080004080080004080004000200204008000000008200000200000201001001001000028000020200400000c00004000000100404000400020020100800) (.leaf 0x20008080080004008080080008000004020008000040040200000200001000200240040001000200200000008080000800880001000401000408000800800040400400004001000200240004001000200200000100001010000900000410000000010400801000010040002040040001040000041000002000002040002200200000100100000400080400010080010100100008002000800201001008002000800200000000400420008000120008000000080080002000900002000800082000000200202000200200004004000400480000400000020800800080080000c0000080082000080008040004020000220040000400404008000000200400100400100001000080000081000010080010080)))))) (.branch 112 (.branch 104 (.branch 100 (.branch 98 (.branch 97 (.leaf 0x400008800800004004400002002004004000008000020200080010000a000800000100000a00000808000040040040100200200010100010000040040040001000080008000005000010010000880000804008000020000200080008200080000800108000820000100040400004004400004000000104040004004000102002000008000800004000404000088000400080800200400400020200020000080080100100000080080000008040000440002002000108000100004400004200008200000800800100048000800800100040000004040000040000800020080804000080002002020004004000804004000004004000800004004000400420000200820000400010400800000000a000100008) (.leaf 0x2004080080000002002000020044000042000020200000a00004000800004000080800080002800002010080080004000044010000010000008008010040010004001000000110004001000002100001001002020004000120000024000080080008008100020000000008002008002000080008080001000408001000420020000100100100008100100100000008000080080400000008010100100008400008000210000208000040100020200200008000500008020040000000400800010004010800000401000010001010004000400040200000000a00001000200240001000200200800002010020002004000220004010002000000202000008000820000400420000000200208000400400800)) (.branch 99 (.leaf 0x4000820008002020008002000080084000000800200004200000200200200400404000200200200000002010010000010010000040010006000040010004100100002000800100012000800000100001001010000108000080088000080020000080020080080100000801004004000008001000004800000804000808002000040200040042000001200040040000040001000002000022000100100008002008002020000040041000100000003000020020100000200200200202000200010010010000000a00000110010010000800100008800800040010040010000800800000018000010400008000c000004020000020000880000804008000200000040200200002000a0004000008200080008) (.leaf 0x2010002010000402000402000004000004000200204010010000010044000008000001040008001010020020000010080000040002040080000800802010000020200080100008000100200080000208000220000100400100010002400100000300010000002000200200000010100100000600001001010000040040400020002100002100002002002002020002000002000200010002000a000040040002100002020008000000040200008000020004200020000104040008000100010020400400040040000200400020000410000200800200000800200000801000101000020800100020800004800008000200200008000100104000200200000001008010001010000208001000200005000004))) (.branch 102 (.branch 101 (.leaf 0x2000000042000002000802000840002000802000800020100004100100002100000000082020004000080080100200200001100000080000200201000008008000010002000404004004004010000022000020400100001008001100000000408000401000005000004200080200080000000400040010400010010040010000400810002010000042000040000040800040400001002000002000022000022000005000020004020080080000040200080020080080200080020000040002004000100024000082000080002100002020000002008008000000102000100008008000200200200200200010200010100100200000a0000001000081000002004020004001020000044001004000002000040) (.leaf 0x40080004010080010040000004000020020002002080008000800080000080108000008100800080008008000004000100200204008000200200001100001100100008000408000040008020400020040000008000000400800080010200200800002400080002010000410010000400400400400001000400000400401010000030000800800040002040001000001002020000020800040080004800008080008040000004020000801000001000010800001000410000081000400081000008003000002002000001001002002008002000008020080004010080010000220004000208000000020004100100000000101001020000024000020100004020000800202000020002000080084000800200)) (.branch 103 (.leaf 0x40000140000020100020020000100020020100020010000200410000400400000400000a000004004008004008000001000080028001004000008008080020010000010010000110000020040040100020000400400200200400000400100400100400000a002000008004040010001040010000020021004000000020020010000200204000104010000040000040100200200100100000400080000100100100100400000880000800401001000100010001001000002100400002010008010010000408000008400004004004004008000000044000044000080010010080010010040000040000000100800010800040040000500000210000200400200400004200200400000a0000040000040080400) (.leaf 0x4080002010080010000800800022004000020000020000840040000400060000000020400020800040008000800108008000000108000100004800004100000004004000080024004000040040004004080020001001000000080800800021001000020080000200240040002000402000008400008000008000208000200200200020100000008001100200200008020001004000000024000004040040000401001020004000400010040100020004010100010020040004000010000400800040800020400020040000080000040040081000003000004008002000208002004000000202000200080008000200080000200088000010200080010002200200000201000400000081000400082000200)))) (.branch 108 (.branch 106 (.branch 105 (.leaf 0x10001001010004010004000010000009001000008000040010002040010000102000010100002010002000801002000000400020042000401000040800020020000410010020000400400004010010400000004000804000000020024000080080004800004020020000200800020400000040400800040000a00000820002004000404000022000400008008020000200200000404004000040008002000c00040000008002000802000008042000080080000000440000200200408002000102000002010002100010000082000002000080004000002080080000801000401000400802004000080010080002080000080000110002000100004004800800002000800101000081000002000800080100) (.leaf 0x80200200000000180000080100040100040080100010000001001002000042010001001000004004040100001100000100100800800008001000100100008100100000084004000040100100004000040004080000800081001000101001000008100800008000080000001000080200010041000200040000480010000400040082002000000004008008008008080004040000802000082000100100800000880000400400800000040080008010020000000420080010040008000401000008201000200008000008000400400028000020040200080000a00080000400040000040400040800004080010010001080010010000021000004000020100010000000900000400410000400400800002002)) (.branch 107 (.leaf 0x10080000080002002080001080001002002010000000008040001020004020040004000100108001000800080004800000400480000000200204000400400200001008000200004004000108000020100021000800800000820020000080200200200200000800080040080008080000040008000020020004020020004002020000104020004000200200002000002002100080000080000201001000020004004200020004004002004008008000084000042000040080000400000400200202000202000000004200000a00200004000800408008000020080010000080400010020000080080040200400040008400000a0004000000804000080040002002000401001040001001002002000400000) (.leaf 0x2000410000810000800800020802000020400020080002080000100820000802000000002100002020004010000090020000004000010004010004080100100000400400080400400004400400080000004000102000082002000002000020020002002080100000802000000080102000002100800080000400402004000000040014000002010004010004040010002000100011001000080010080000810100000000810000020080080008080080002080080002008020000002000402000000400002000400400082000400400080010010040010000400440010000010010000400400400002040400002040000200002000010202000010020200200008000000208020000080080200002002))) (.branch 110 (.branch 109 (.leaf 0x20020000401000200820020000801000000200400000001020001020001001000021000005000020004000800002002000200082002000004200080800004080008080000100208000008020200020100000008000810000090000400000400020020800000480000400800040000800020800040040800000820000840001002000080002000003000002000880002000802000080200080004100100001200080000080001004008008000100200200010100010000800800080080000400008008020000c00001020000001008008000800800800800800000000401000081000080080400080002008040000804040000004000088000080802000100008080080100000400100008000400100002002) (.leaf 0x10010080080000000400090010000400004080004400400004000200401001004000008400000200008100000300004001004001000010010000010010200000400400084004000200040200000040400400080008000800100100208000000200800100100000200208000000200408000004400008200008000400404000208008000000004008020020000a0000800080400080002000008000801080008001000010802000010200040000a000010400000400010000200208000400100400100001400100000900000400400800001000000010100002100000401000081010002000400080002040004004000400040000104004000100402000004100010100008008010000200200014000010000)) (.branch 111 (.leaf 0x8000200000800108000800002100001200001002000080002000102000010004008100008010004080000201002002000001000020020000a000001008001008000100104004000008000040040004004100100001000400800000020008010801000400010020008020001020000020100021000100002020002020000004000200040104000080080100200000240000000204004004004000008010000800810000008000800800020800200008800200002000000102008020000100100800002800040040000100000400400040042000000004008040000440001000201008000204000400008020020000401000220020000001008000200400800800004001004001004001004001000000002002) (.leaf 0x100010000400500000200410000400000200400400040040000800040040000040080008080800040008100010100002000210002000000010200010000800802040040000040400080000402000080001001040000200800200080000100004100800200080200004010000080410000400400008400004004008080000001004001004001000001000008008000400100400100020400400020020400400000820020000000820000040008000040002008002040008002040002008000000010020100100000804004020000050000800042002000002040010040010000080000080082000080010000100100000204004000100050000100040200020004010002000400090020002004000400000080))))) (.branch 120 (.branch 116 (.branch 114 (.branch 113 (.leaf 0x80000404080000100204000040200040100400020001004000004004020004000008009000008008000800220020000200080000080080200080800200020002000000420000010012000400004004010010000410000410000400100400100400000c00000000800090010000800010800008008000008008010080000800200800040000800001800200040000200201004000000044000008010010010010040008000040044000404000080001400080000400800800000401000080020080002010000080010080020000022000022002000002080080001001000201001000202000000100040080001080100040000040040001000040040008001001000201002002000001008001001000200) (.leaf 0x800800080080000200000400080400008080200008001002002010010001001000002002000003000002080000808080000408000000008400004800004008002002002000201001002002002000200001001000008000080000080408000400004008008080004080002000002000202000022000200002020002000100110000050000008000008008008008008008040008002002000042002000020002020000240002000000200000080010004008000808008080008010004000800040200040000002200000240000140002000100200010080001008008000480008008000010000401000040400400020000220000140000000040040100200001080000808080000808000100800100000801000)) (.branch 115 (.leaf 0x800800008020020000400008000040400040002002200004200000101001001001004000010010000100040001001000140000000040009001000040100008000204000400000200044000008200400040008200000204001000400084001000400001080000200001010000101010000201000200000001000500001000400800000040080200200001800080000440000401000004004000020008001001004004020008001001000100800000080800001080001100001000041000040040004200080200080004004000040000040044000100004001002000004100004000200202004001000100200001200000300000800100800000101000200004010080080000200800210000800204000200000) (.leaf 0x40040000000402040040002000040008040400008200004200008000008000020044000008040008020000004000100800100100024000800100100020100000210000100810000400400800010010000100200000200202002002002000040010040010200200000004000000200040044000040040200040040000100100404000204000100002100200400000800800002000400080800000800002002400000280002002000201000200010011000000200000200210010000200200021001000040000804040000204000020000200802002000200200000804000804000000800010800010400001004400010010000000400404000010011000008001010000201000210000001008000201000200))) (.branch 118 (.branch 117 (.leaf 0x10010000110010000200200002000001100001002000804000800024000020800000800020000220000200000200080400008400001002200080002008001010010001001000100100010010000400100000400100020000400002400008001001008001001020002000400008020020000c000000200200001001080008010001010000020081000008080000408020000000400024004000100008002100004004000008002020000200008008010040000040200000410000408008000020080100000004100002080002004020000010010100008000080080000300000100200208000100200010040000804000002040002004010000010010800200004008200001000200088001004000200080000) (.leaf 0x2000020000804020004000200200008802000008020004001000200080020000044001000040200080000400810002010000102000010000100800010400080000280000041001000100100008000008200040008002008008000088002000002002080000002002000400040400800000800020400020400000400440004008008000044000040004040000440004000000400000800080400400800001002080002000081000082000040012000020008000020008040010000020020100400004000400001000300000400401004000202002000040010004000440010004000080080400000020200000a00000804004000020000020800020800004010000002000200080210002000204000200080)) (.branch 119 (.leaf 0x20002020002000020000060002000012000010040020100100000801000020001000008800004004008004010000200201010001000004000002200200002001000010010000200020100100201000000820000800400100041000081000000020020080400100040020008020008000020004020008020008020000004002000021000011002000008002000008002010020010010000100000100100002100001001002000040040020800100002800010100010000400000420002001000080021000001010010080020000100101000000004080008080080002080000102008000000104000000010002008000200800108010000802000100200100004000008100000208000020024000200020020) (.leaf 0x400000400000802000080082000080080800080080004004000408000208000020004004000200400020200200000102002002002000020000004020004100002000210010000800200800202000001000200001000000084000104000020080080002100020002080000108000408000040000008400000840008100000800042000040082000080080004080004040000040004000200404000020400000200020000400400040041000020100005000004100002002004020004000000100200000001001200001100000201000201001000010080008000000402080000102008010000100400100400400040040100000800040800000010010040040004004004000000140004004004000004100004)))) (.branch 124 (.branch 122 (.branch 121 (.leaf 0x800800080080002000080202000000200008008080000040000200440001001000020040040400020200040000404001040000204001000200000001400001000420000820000000080020004800080020400004020000080220000020000080080004200004020080000081001001001001001000010010001001000080001000200000010004009000004200004008010004000200080020000080020080020200080020000040040080400080002010400000880010080000000802000401001000040004400040000400104000400100001000009000008020020000100008000048000040100008020080002080000200020000022008000200020020000000810000410000420000400008400800008) (.leaf 0x20000800008000800108020000040800040100800080002010001080010000020001002000004004020200200000400100800000080800004080400100004008002010010000000048002000010010040000400401008000041008001000080081000001000001040000100000100040200004200010010100040100004010000810000000040010800001040010000101000101000100100004005000000100100000400404004000040010400010400010004010004010040010000001001001001000040040000400400000040400400040004100040010001100040010000080001000084000010004008040040004004000048010004000000040000100000900000100800100100800100100800100)) (.branch 123 (.leaf 0x200000820200000020000200080020200080020800010040000201040001001010001000008000008200001000010000410000040010080080401000040010000040040002000802000800020008020008000400401002000000020020102000101000002002020020000400080801001000010800001000400010080001002004000024000082000000080002002000120000100020201001000008010001200010000008001020001000020080081000004080080000104020000000104004000008002008000004004008000048002000041000021000000002000200400120002000400100200080008008008010010080008008008000010010000002040002000800140000400000402000802000100) (.leaf 0x100004100008008000080024000020020080020080002004000280000400024000402000000200020004000804000080000404000404000004800004080004000010010000200400404000200001001001001004000100201000201004000200000200000500000410000040090000200020200010010020080000040000208008000800800008010000010200008000080080080800010040010800010010040010080010000008008000004040004001000040000800804001004000010400000040400000440000800200800210000400004020080000000880000800220000800200804000800020800002000200000220000042000200040200080020040000840080020000040010000800040010))) (.branch 126 (.branch 125 (.leaf 0x8002000800204000804000000808002000800200010000810001000010000090001000004080800004000010020020000110000020008020020100020008000220000420000040400400040040400000040200001000400800800800800800801000400000800800020000820001001000010010800000810010000000820020000010020020004020020000020020004010000800010080008040000800040080000400408010001000080000101000100000400880000100800100400021001000000000802002000202002020000200800008000040004004004040004004004000018000010100040080008080100040008000080000080004004200080001200080000080000100020101000020080) (.leaf 0x8000420020001000081008000020020080400004000410002000110000002000024000020100400004010020020001010001000014000000001010001000220000120000000040100100010010040100200008000101000080208001000200000000880100000810001002010002000021000000000820000400400800082000200042000020004200020040004080000000800200000040008001800200040000208000201001002002000003000000002000800202000800202000100000008080004080002100002004008000010011000009000000004000400100404000408000400101001000004000800204004000400404000000800200004004004008008008008000024004004000000020)) (.branch 127 (.leaf 0x20000804008000400008020004000010400010800020008010000200010020008000040040002200002000808000000800040108000020800100020800040002000200402000402000020402000400020200000008000808008000408000400002800000000800802020002020000080012000002000002080002010002000208008000000040008020020040200008000080084000080024000100100000000800280020000800200001000401000400000800802002000200200800804004000002004004008002008002004004000002000010000020080080008008020000080030000080020200004020000600000220000200000204000200400001080000804080000800204000800200000801000) (.leaf 0x40008008020020004000020020004040008008000400000020100100400000800120000080800080100008040100000900008008040000200200008000800020200000a0000100040010002000100040010080010020020000410000000040400040000800800800800080200400000200008200400002200002008080020020002002000010020001004020004010000001000400400000020100100400400000420000080400082000020022000002000808008000020020002000802000202000040008200040000408000000400010010020004040002000004040004000060002004000040000010002020000220000400090000402000080200040080020000480020040000200200020020400000))))))))

private def fastRow (m : Nat) : Nat := E19StarRowCache.get m

private def fastPartner (label c : Nat) : Nat := (partners.get label >>> (169*c)) % (2^169)

theorem row_correct (m : Nat) : fastRow m = rowMask m := E19StarRowCache.correct m

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem partner_correct : ∀ (i : Fin 128) (c : Fin 13),
    fastPartner i.val c.val = partnerMask E19StarPointMaps128.maps[i.val]!.1
      E19StarPointMaps128.maps[i.val]!.2 c.val := by decide +kernel

private def accept (L : List Nat) (packed : Nat) : Bool :=
  verify fastRow (fastPartner (packed%128)) L (packed/128)

theorem good (L : List Nat) (packed : Nat) (h : accept L packed = true) :
    ∃ f g c, check L f g c = true := by
  let ix : Fin 128 := ⟨packed % 128,Nat.mod_lt _ (by decide)⟩
  let fg := E19StarPointMaps128.maps[ix.val]!
  refine ⟨fg.1,fg.2,packed/128,?_⟩
  exact sound fastRow (fastPartner ix.val) L fg.1 fg.2 (packed/128)
    (E19StarPointMaps128.maps_ok ix) row_correct
    (fun c hc => partner_correct ix ⟨c,hc⟩) h

end E19StarPairMaskCache
end


section

/- Relabel a point mask with a single traversal of its thirteen bit positions. -/

open E19H3Case5BitPartition (encodePoints)
open E19StarOutsidePermutations (label)
open E19StarLayoutOrder (weight)

namespace E19StarFastMaskMap

private def mapMask (code mask : Nat) : Nat :=
  (List.range 13).foldr (fun i s =>
    if mask.testBit i then (1 <<< ((code >>> (4*i)) % 16 % 13)) ||| s else s) 0

private theorem encode_fold (xs : List (Fin 13)) :
    encodePoints xs = xs.foldr (fun i s => (2 ^ i.val) ||| s) 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [encodePoints,List.foldr_cons,ih]

theorem map_eq (code mask : Nat) : mapMask code mask = E19StarOutsideMaskMap.mapMask code mask := by
  have hr : (List.finRange 13).map Fin.val = List.range 13 := by decide
  rw [mapMask,E19StarOutsideMaskMap.mapMask,encode_fold,List.foldr_map,List.foldr_filter,
    ← hr,List.foldr_map]
  apply congrArg (fun f : Fin 13 → Nat → Nat => (List.finRange 13).foldr f 0)
  funext i s
  simp only [label,Fin.val_ofNat,Nat.one_shiftLeft]

private def skip (xs : List Nat) (i : Nat) : Bool :=
  Nat.blt i 2303 && Nat.blt
    (weight ((xs.map (mapMask (E19StarInsideCodeIndex.codeAt i))).dedup.insertionSort (· ≤ ·)))
    (weight xs)

theorem skip_eq (xs : List Nat) (i : Nat) :
    skip xs i = E19StarInsideCertificateTree.skipValid xs i := by
  have h : mapMask (E19StarInsideCodeIndex.codeAt i) =
      E19StarOutsideMaskMap.mapMask (E19StarInsideCodeIndex.codeAt i) :=
    funext (map_eq _)
  rw [skip,h]
  rfl

end E19StarFastMaskMap

end

section

/-! Extend a checked coloring of a prefix by one last block. -/

open E19StarPairAvailabilityCert

namespace E19StarOutsideLastExtension

private def packedLast (length colors last : Nat) : Nat :=
  colors % 2^(4*length) ||| (last <<< (4*length))

private theorem digit_before (colors last i n : Nat) (hi : i < n) :
    digit (packedLast n colors last) i = digit colors i := by
  apply Nat.eq_of_testBit_eq
  intro bit
  change ((packedLast n colors last >>> (4*i)) % 2^4).testBit bit =
    (((colors >>> (4*i)) % 2^4).testBit bit)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : bit < 4
  · have hi' : 4*i + bit < 4*n := by omega
    simp [packedLast,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,Nat.testBit_or,hb,hi',Nat.not_le_of_lt hi']
  · simp [Nat.testBit_mod_two_pow,hb]

private theorem digit_last (colors last n : Nat) (h : last < 13) :
    digit (packedLast n colors last) n = last := by
  have he : last % 2^4 = last := Nat.mod_eq_of_lt (by omega)
  conv_rhs => rw [← he]
  apply Nat.eq_of_testBit_eq
  intro bit
  change ((packedLast n colors last >>> (4*n)) % 2^4).testBit bit =
    (last % 2^4).testBit bit
  have ha : ¬ 4*n + bit < 4*n := by omega
  have hb : 4*n ≤ 4*n + bit := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  simp [packedLast,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_or,ha,hb]

private theorem rows_last (L : List Nat) (b colors last : Nat) (h : last < 13) :
    rows (L ++ [b]) (packedLast L.length colors last) = rows L colors ++ [(b,last)] := by
  unfold rows
  rw [List.zipIdx_append,List.map_append]
  simp only [Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil]
  change L.zipIdx.map (fun (x,i) => (x,digit (packedLast L.length colors last) i)) ++
      [(b,digit (packedLast L.length colors last) L.length)] = _
  rw [digit_last _ _ _ h]
  congr 1
  apply List.map_congr_left
  intro row hr
  obtain ⟨x,i⟩ := row
  exact congrArg (x, ·) (digit_before _ _ _ _ (by
    have ht := List.snd_lt_add_of_mem_zipIdx hr
    simpa using ht))

private theorem neighbors_last (i b : Nat) (L : List Nat) :
    E19StarCompletionFast.neighbors i (L ++ [b]) =
      E19StarCompletionFast.neighbors i L ||| if b.testBit i then b else 0 := by
  induction L with
  | nil => simp [E19StarCompletionFast.neighbors]
  | cons x L ih =>
    simp only [List.cons_append,E19StarCompletionFast.neighbors,ih]
    split <;> simp [Nat.or_assoc]

private theorem available_last {L : List Nat} {R : Nat × Nat} {f g b : Nat}
    (h : available L f g R = true) : available (L ++ [b]) f g R = true := by
  simp only [available,Bool.and_eq_true,List.all_eq_true] at h ⊢
  refine ⟨h.1,fun i hi => ?_⟩
  have hr := h.2 i hi
  rw [neighbors_last,Nat.testBit_or]
  simpa only [← Bool.or_assoc,hr,Bool.true_or]

private def lastFits (L : List Nat) (f g packed b last : Nat) : Bool :=
  (rows L packed).all (fun row => decide (agree row (b,last))) &&
    available (L ++ [b]) f g (b,last)

theorem extend {L : List Nat} {f g packed b last : Nat}
    (h : check L f g packed = true) (ht : lastFits L f g packed b last = true) :
    check (L ++ [b]) f g (packedLast L.length packed last) = true := by
  simp only [lastFits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hc : last < 13 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ht.2).1
  simp only [E19StarPairAvailabilityCert.check,rows_last _ _ _ _ hc,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.pairwise_append,List.pairwise_singleton, List.mem_singleton] at h ⊢
  refine ⟨⟨h.1.1,h.1.2,trivial,?_⟩,?_⟩
  · intro row hr row' he
    subst row'
    exact ht.1 row hr
  · intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact available_last (h.2 row hr)
    · obtain rfl := List.mem_singleton.mp hr
      exact ht.2


private theorem available_swap (L : List Nat) (a b f g : Nat) (R : Nat × Nat) :
    available ((L ++ [a]) ++ [b]) f g R = available ((L ++ [b]) ++ [a]) f g R := by
  unfold available
  congr 1
  apply List.all_congr rfl
  intro i
  simp only [neighbors_last]
  have hcomm :
      (E19StarCompletionFast.neighbors i L ||| (if a.testBit i then a else 0)) |||
          (if b.testBit i then b else 0) =
        (E19StarCompletionFast.neighbors i L ||| (if b.testBit i then b else 0)) |||
          (if a.testBit i then a else 0) := by ac_rfl
  rw [hcomm]

theorem extendTwo {L : List Nat} {f g packed a b x y : Nat}
    (h : check L f g packed = true)
    (hx : lastFits L f g packed a x = true)
    (hy : lastFits L f g packed b y = true)
    (hxy : agree (a,x) (b,y)) :
    ∃ colors, check (L ++ [a,b]) f g colors = true := by
  have hxc : x < 13 := Nat.blt_eq.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).2).1
  have hnext := extend h hx
  have htail : lastFits (L ++ [a]) f g (packedLast L.length packed x) b y = true := by
    unfold lastFits at hy ⊢
    obtain ⟨hrows,havailable⟩ := Bool.and_eq_true_iff.mp hy
    rw [rows_last _ _ _ _ hxc,List.all_append]
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · simp [hrows,hxy]
    · rw [available_swap]
      exact available_last havailable
  exact ⟨_,by simpa only [List.append_assoc,List.singleton_append] using extend hnext htail⟩

end E19StarOutsideLastExtension

end

section

/-! Verify several last blocks using one checked prefix coloring. -/

open E19StarPairAvailabilityCert

namespace E19StarOutsideLastPlans

private abbrev Plan := Nat × List Nat

private def maps (code : Nat) : Nat × Nat :=
  E19StarPointMaps128.maps[code%128]!

private def checkPlan (L : List Nat) (p : Plan) : Bool :=
  let labels := maps p.1
  E19StarPairMaskCache.accept L p.1 &&
    p.2.all (fun w => E19StarOutsideLastExtension.lastFits L labels.1 labels.2 (p.1/128)
      (w/16) (w%16))

private theorem check_exact (code : Nat) (L : List Nat)
    (h : E19StarPairMaskCache.accept L code = true) :
    check L (maps code).1 (maps code).2 (code/128) = true := by
  let ix : Fin 128 := ⟨code%128,Nat.mod_lt _ (by decide)⟩
  exact E19StarPairAvailabilityTable.sound _ _ L _ _ (code/128)
    (E19StarPointMaps128.maps_ok ix) E19StarPairMaskCache.row_correct
    (fun c hc => E19StarPairMaskCache.partner_correct ix ⟨c,hc⟩) h

theorem prefix_certificate (L : List Nat) (code : Nat)
    (h : E19StarPairMaskCache.accept L code = true) :
    let labels := E19StarPointMaps128.maps[code%128]!
    check L labels.1 labels.2 (code/128) = true :=
  check_exact code L h

theorem verified (L : List Nat) (p : Plan) (h : checkPlan L p = true) {w : Nat}
    (hw : w ∈ p.2) :
    ∃ f g c, check (L ++ [w/16]) f g c = true := by
  unfold checkPlan at h
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨_,_,_,E19StarOutsideLastExtension.extend
    (check_exact p.1 L hp) (List.all_eq_true.mp hc w hw)⟩

private def covered (plans : List Plan) : List Nat :=
  plans.flatMap (fun p => p.2.map (· / 16))

theorem verified_all (L : List Nat) (plans : List Plan) (h : plans.all (checkPlan L) = true)
    {b : Nat} (hb : b ∈ covered plans) :
    ∃ f g c, check (L ++ [b]) f g c = true := by
  unfold covered at hb
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hb
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
  rw [← he]
  exact verified L p (List.all_eq_true.mp h p hp) hw

end E19StarOutsideLastPlans

end

section

/-! Reuse a prefix's point-pair neighborhood matrix across last-block checks. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (add slot slot_add)
open E19StarOutsideLastPlans (Plan)

namespace E19StarOutsideLastMatrix

private theorem slot_fold (L : List Nat) (points : List Nat) (state i : Nat) :
    slot (points.foldl (fun s j => add s j (clip L j)) state) i =
      if i ∈ points then clip L i ||| slot state i else slot state i := by
  induction points generalizing state with
  | nil => simp
  | cons j points ih =>
    have hb : clip L j < 2^13 :=
      Nat.and_lt_two_pow _ (by decide : (8191 : Nat) < 2^13)
    rw [List.foldl_cons,ih,slot_add _ _ _ _ hb]
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ points <;> simp [hi]
    · have hn : i ≠ j := Ne.symm h
      simp [h,hn]

private theorem matrix_bit (L : List Nat) (i j : Nat) (hi : i < 13) (hj : j < 13) :
    (slot (matrix L) i).testBit j = (E19StarCompletionFast.neighbors i L).testBit j := by
  rw [matrix,slot_fold,if_pos (List.mem_range.mpr hi)]
  have hz : slot 0 i = 0 := by simp [slot]
  rw [hz,Nat.or_zero,clip,Nat.testBit_land]
  have hb : (8191 : Nat).testBit j = true := by
    change (2^13-1 : Nat).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  simp [hb]

private theorem neighbors_last (i b : Nat) (L : List Nat) :
    E19StarCompletionFast.neighbors i (L ++ [b]) =
      E19StarCompletionFast.neighbors i L ||| if b.testBit i then b else 0 := by
  induction L with
  | nil => simp [E19StarCompletionFast.neighbors]
  | cons a L ih =>
    simp only [List.cons_append,E19StarCompletionFast.neighbors,ih]
    split <;> simp [Nat.or_assoc]

private def lastAvailable (m f g b c : Nat) : Bool :=
  Nat.blt c 13 && (List.range 13).all fun i =>
    let j := partner f g c i
    !b.testBit i || j == i || (slot m i ||| b).testBit j

private theorem lastAvailable_eq (L : List Nat) (f g b c : Nat) (hp : permOK f g = true) :
    lastAvailable (matrix L) f g b c = available (L ++ [b]) f g (b,c) := by
  unfold lastAvailable available
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have point (i : Nat) (hi : i ∈ List.range 13) :
      (!b.testBit i || partner f g c i == i ||
        (slot (matrix L) i ||| b).testBit (partner f g c i)) =
      (!b.testBit i || partner f g c i == i ||
        (E19StarCompletionFast.neighbors i (L ++ [b])).testBit (partner f g c i)) := by
    by_cases hb : b.testBit i = true
    · have hk : (c + 13 - digit f i) % 13 < 13 := Nat.mod_lt _ (by decide)
      have hbound := List.all_eq_true.mp hp _ (List.mem_range.mpr hk)
      have hj : partner f g c i < 13 :=
        Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hbound).1).1).2
      rw [neighbors_last,if_pos hb,Nat.testBit_or,Nat.testBit_or,
        matrix_bit _ _ _ (List.mem_range.mp hi) hj]
    · have hfalse := Bool.eq_false_iff.mpr hb
      simp [hfalse]
  exact ⟨fun h i hi => point i hi ▸ h i hi,fun h i hi => (point i hi).symm ▸ h i hi⟩

private def prefixWithMatrix (L : List Nat) (M code : Nat) : Bool :=
  let rs := rows L (code/128)
  decide (rs.Pairwise agree) && rs.all (fun row => Nat.blt row.2 13) &&
    useMatrix (E19StarPairAvailabilityTable.required E19StarPairMaskCache.fastRow
      (E19StarPairMaskCache.fastPartner (code%128)) rs) (fun need => (need &&& M) == need)

private def planWithMatrix (L : List Nat) (M : Nat) (p : Plan) : Bool :=
  let label := E19StarPointMaps128.maps[p.1 % 128]!
  let rs := rows L (p.1 / 128)
  prefixWithMatrix L M p.1 &&
    p.2.all (fun w => rs.all (fun row => decide (agree row (w/16,w%16))) &&
      lastAvailable M label.1 label.2 (w/16) (w%16))

private theorem plan_eq (L : List Nat) (p : Plan) :
    planWithMatrix L (matrix L) p = E19StarOutsideLastPlans.checkPlan L p := by
  let ix : Fin 128 := ⟨p.1%128,Nat.mod_lt _ (by decide)⟩
  have hp := E19StarPointMaps128.maps_ok ix
  unfold planWithMatrix E19StarOutsideLastPlans.checkPlan
  dsimp only
  have hpref : prefixWithMatrix L (matrix L) p.1 = E19StarPairMaskCache.accept L p.1 := rfl
  rw [hpref]
  apply congrArg (Bool.and (E19StarPairMaskCache.accept L p.1))
  apply List.all_congr rfl
  intro w
  change (_ && lastAvailable (matrix L) _ _ _ _) =
    E19StarOutsideLastExtension.lastFits _ _ _ _ _ _
  unfold E19StarOutsideLastExtension.lastFits
  rw [lastAvailable_eq _ _ _ _ _ hp]
  rfl

private def checkPlans (L : List Nat) (plans : List Plan) : Bool :=
  useMatrix (matrix L) fun M => plans.all (planWithMatrix L M)

theorem checkPlans_eq (L : List Nat) (plans : List Plan) :
    checkPlans L plans = plans.all (E19StarOutsideLastPlans.checkPlan L) := by
  have force_eq (m : Nat) (f : Nat → Bool) : useMatrix m f = f m := by
    cases m <;> rfl
  unfold checkPlans
  rw [force_eq]
  exact List.all_congr rfl (fun p => plan_eq L p)

end E19StarOutsideLastMatrix


/-! Check pair colors with one pass over the blocks and packed neighbor masks. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPairAvailabilityTable E19StarPairMaskCache
open E19StarPackedColorCheck (slot add slot_add scan)

namespace E19StarLastNeighborhood

private theorem slot_or (a b i : Nat) : slot (a ||| b) i = slot a i ||| slot b i := by
  rw [slot, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rfl

private theorem slot_and (a b i : Nat) : slot (a &&& b) i = slot a i &&& slot b i := by
  let mask := 2^13 - 1
  change ((a &&& b) >>> (13*i)) &&& mask =
    ((a >>> (13*i)) &&& mask) &&& ((b >>> (13*i)) &&& mask)
  rw [Nat.shiftRight_and_distrib]
  conv_lhs => rw [← Nat.and_self mask]
  ac_rfl

private theorem slot_bit (s i j : Nat) (hj : j < 13) :
    (slot s i).testBit j = s.testBit (13*i+j) := by
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj,Bool.and_true]

private theorem slots_injective {a b : Nat} (h : ∀ i, slot a i = slot b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have he : 13 * (k / 13) + k % 13 = k := by omega
  simpa only [slot_bit _ _ _ (Nat.mod_lt k (by decide : 0 < 13)),he] using
    congrArg (fun m : Nat => m.testBit (k%13)) (h (k/13))

private def tile : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b => b + 8192 * tile n b

private theorem tile_mul (n b : Nat) : tile n b = b * tile n 1 := by
  induction n with
  | zero => simp [tile]
  | succ n ih => simp only [tile,ih,Nat.mul_add,Nat.mul_one]; ac_rfl

private theorem slot_tile (n b i : Nat) (hb : b < 8192) (hi : i < n) :
    slot (tile n b) i = b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change (b + 8192 * tile n b) &&& (2^13-1) = b
      rw [Nat.and_two_pow_sub_one_eq_mod]
      change (b + 8192 * tile n b) % 8192 = b
      omega
    | succ i =>
      have hdiv : 2^(13*(i+1)) = 8192 * 2^(13*i) := by
        rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
      simp only [slot,tile,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,hdiv,
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 8192),
        Nat.div_eq_of_lt hb,Nat.zero_add]
      simpa only [slot,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod] using
        ih i (by omega)

private def broadcast (b : Nat) : Nat := b * tile 13 1

private theorem slot_broadcast (b i : Nat) (hb : b < 8192) (hi : i < 13) :
    slot (broadcast b) i = b := by
  rw [broadcast,← tile_mul]
  exact slot_tile _ _ _ hb hi

private theorem fold_slots (f : Nat → Nat) (hf : ∀ i, f i < 8192)
    (is : List Nat) (s i : Nat) :
    slot (is.foldl (fun s j => add s j (f j)) s) i =
      if i ∈ is then f i ||| slot s i else slot s i := by
  induction is generalizing s with
  | nil => simp
  | cons j is ih =>
    rw [List.foldl_cons,ih,slot_add _ _ _ _ (hf j)]
    by_cases he : j = i
    · subst j
      by_cases hi : i ∈ is <;> simp [hi]
    · simp [he,Ne.symm he]

private theorem slot_row (b i : Nat) :
    slot (fastRow b) i = if i < 13 ∧ b.testBit i = true then 8191 else 0 := by
  let f (j : Nat) := if b.testBit j then 8191 else 0
  have he : (fun (s j : Nat) => if b.testBit j then add s j 8191 else s) =
      fun s j => add s j (f j) := by
    funext s j
    cases hj : b.testBit j <;> simp [f,hj,add]
  have hf (j : Nat) : f j < 8192 := by unfold f; split <;> decide
  rw [row_correct,rowMask,he,fold_slots f hf]
  by_cases hi : i < 13 <;> cases hb : b.testBit i <;>
    simp [f,List.mem_range,hi,hb,slot]

private def addBlock (b s : Nat) : Nat :=
  (fastRow b &&& broadcast (b%8192)) ||| s

private def aggregate (L : List Nat) : Nat := L.foldr addBlock 0

theorem aggregate_append (L R : List Nat) :
    aggregate (L ++ R) = aggregate L ||| aggregate R := by
  induction L with
  | nil => simp [aggregate]
  | cons b L ih =>
    change addBlock b (aggregate (L ++ R)) = addBlock b (aggregate L) ||| aggregate R
    rw [ih,addBlock,addBlock,Nat.or_assoc]

theorem aggregate_snoc (L : List Nat) (b : Nat) :
    aggregate (L ++ [b]) = addBlock b (aggregate L) := by
  rw [aggregate_append,Nat.or_comm]
  simp [aggregate,addBlock]

private theorem slot_aggregate (L : List Nat) (i : Nat) :
    slot (aggregate L) i = if i < 13 then clip L i else 0 := by
  induction L with
  | nil => simp [aggregate,slot,clip,E19StarCompletionFast.neighbors]
  | cons b L ih =>
    change slot ((fastRow b &&& broadcast (b%8192)) ||| aggregate L) i = _
    rw [slot_or,slot_and,slot_row,ih]
    by_cases hi : i < 13
    · rw [slot_broadcast _ _ (Nat.mod_lt _ (by decide)) hi]
      have hm : b % 8192 = b &&& 8191 := (Nat.and_two_pow_sub_one_eq_mod b 13).symm
      cases hb : b.testBit i <;>
        simp only [hi,hb,true_and,if_true,Bool.false_eq_true,if_false,hm,clip,E19StarCompletionFast.neighbors,
          Nat.and_or_distrib_right,Nat.zero_and,Nat.zero_or]
      rw [show 8191 &&& (b &&& 8191) = b &&& (8191 &&& 8191) by ac_rfl, Nat.and_self, Nat.or_comm]
    · simp [hi]

private theorem aggregate_eq (L : List Nat) : aggregate L = matrix L := by
  apply slots_injective
  intro i
  rw [slot_aggregate,matrix,fold_slots (clip L)
    (fun _ => Nat.and_lt_two_pow _ (by decide : 8191 < 2^13))]
  simp [List.mem_range,slot]

theorem addBlock_matrix (b : Nat) (L : List Nat) :
    addBlock b (matrix L) = matrix (L ++ [b]) := by
  rw [← aggregate_eq, ← aggregate_snoc, aggregate_eq]

end E19StarLastNeighborhood


/-! Reuse a prefix's point-pair neighborhood matrix across last-block checks. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (add slot slot_add)
open E19StarOutsideLastPlans (Plan)

namespace E19StarOutsideBitPlanMatrix

private def colorMask : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rs => (r.1 <<< (13*r.2)) ||| colorMask rs

private theorem agreeOfDisjoint (rs : List (Nat × Nat)) (a : Nat × Nat)
    (h : colorMask rs &&& (a.1 <<< (13*a.2)) = 0) :
    ∀ r ∈ rs, agree r a := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [colorMask, Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at h
    intro s hs
    rcases List.mem_cons.mp hs with hs | hs
    · subst s
      by_cases hc : r.2 = a.2
      · apply Or.inr (Or.inr _)
        apply (Nat.shiftLeft_eq_zero_iff (n := 13*a.2)).mp
        rw [Nat.shiftLeft_and_distrib]
        simpa only [hc] using h.1
      · exact Or.inr (Or.inl hc)
    · exact ih h.2 s hs

private def packRows : List (Nat × Nat) → Option Nat
  | [] => some 0
  | r :: rs =>
    match packRows rs with
    | none => none
    | some rest =>
      let word := r.1 <<< (13*r.2)
      if rest &&& word == 0 then some (word ||| rest) else none

private theorem packRows_sound (rs : List (Nat × Nat)) (colors : Nat)
    (h : packRows rs = some colors) :
    colorMask rs = colors ∧ rs.Pairwise agree := by
  induction rs generalizing colors with
  | nil => simpa [packRows,colorMask] using h
  | cons r rs ih =>
    simp only [packRows] at h
    cases ht : packRows rs with
    | none => simp [ht] at h
    | some rest =>
      have ⟨hm,hp⟩ := ih rest ht
      simp only [ht] at h
      split at h
      next hc =>
        have hd := agreeOfDisjoint rs r (by rw [hm]; exact beq_iff_eq.mp hc)
        refine ⟨?_, List.pairwise_cons.mpr ⟨fun s hs => ?_,hp⟩⟩
        · rw [colorMask,hm,Option.some.inj h]
        · exact (inferInstance : Std.Symm agree).symm _ _ (hd s hs)
      next => contradiction

private def requiredOK (rs : List (Nat × Nat)) (M code : Nat) : Bool :=
  rs.all (fun row => Nat.blt row.2 13) &&
    useMatrix (E19StarPairAvailabilityTable.required E19StarPairMaskCache.fastRow
      (E19StarPairMaskCache.fastPartner (code%128)) rs) (fun need => (need &&& M) == need)

private theorem useMatrix_apply (m : Nat) (f : Nat → Bool) :
    useMatrix m f = f m := by
  cases m <;> rfl

open E19StarPairAvailabilityTable (slot_bit rowMask_bit partnerMask_bit partner_lt)
open E19StarPairMaskCache (fastRow fastPartner row_correct partner_correct)

private def lastAvailableFast (M label b c : Nat) : Bool :=
  Nat.blt c 13 &&
    useMatrix (fastRow b &&& fastPartner label c) fun need =>
      (need &&& E19StarLastNeighborhood.addBlock b M) == need

private theorem lastAvailableFast_sound (L : List Nat) (ix : Fin 128) (b c : Nat)
    (h : lastAvailableFast (matrix L) ix.val b c = true) :
    available (L ++ [b]) E19StarPointMaps128.maps[ix.val]!.1
      E19StarPointMaps128.maps[ix.val]!.2 (b,c) = true := by
  let f := E19StarPointMaps128.maps[ix.val]!.1
  let g := E19StarPointMaps128.maps[ix.val]!.2
  have hfg : permOK f g = true := E19StarPointMaps128.maps_ok ix
  unfold lastAvailableFast at h
  simp only [useMatrix_apply] at h
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hc,List.all_eq_true.mpr ?_⟩
  intro i hi
  change (!b.testBit i || partner f g c i == i ||
    (E19StarCompletionFast.neighbors i (L ++ [b])).testBit (partner f g c i)) = true
  by_cases hb : b.testBit i = true
  · let j := partner f g c i
    by_cases he : j = i
    · simp [hb,show partner f g c i = i from he]
    · have hi' := List.mem_range.mp hi
      have hj := partner_lt f g c i hfg
      have hr := rowMask_bit b i j hi' hj hb
      have hx := partnerMask_bit f g c i j hi' hj rfl he
      have hbit : (fastRow b &&& fastPartner ix.val c).testBit (13*i+j) = true := by
        rw [row_correct,partner_correct ix ⟨c,Nat.blt_eq.mp hc⟩,Nat.testBit_land]
        exact Bool.and_eq_true_iff.mpr ⟨hr,hx⟩
      have hs := congrArg (fun n : Nat => n.testBit (13*i+j)) (beq_iff_eq.mp hm)
      simp only [Nat.testBit_land,hbit,Bool.true_and] at hs
      rw [E19StarLastNeighborhood.addBlock_matrix,← slot_bit _ _ _ hj,
        E19StarOutsideLastMatrix.matrix_bit _ _ _ hi' hj] at hs
      simp [show (E19StarCompletionFast.neighbors i (L ++ [b])).testBit (partner f g c i)
        = true from hs]
  · simp [Bool.eq_false_iff.mpr hb]

private def planWithColors (L : List Nat) (M : Nat) (p : Plan) : Bool :=
  let label := p.1 % 128
  let rs := rows L (p.1 / 128)
  match packRows rs with
  | none => false
  | some packed =>
    requiredOK rs M p.1 &&
    useMatrix packed fun colors => p.2.all fun w =>
      (colors &&& ((w/16) <<< (13*(w%16)))) == 0 &&
      lastAvailableFast M label (w/16) (w%16)

private theorem plan_sound (L : List Nat) (p : Plan)
    (h : planWithColors L (matrix L) p = true) :
    E19StarOutsideLastPlans.checkPlan L p = true := by
  let ix : Fin 128 := ⟨p.1%128,Nat.mod_lt _ (by decide)⟩
  unfold planWithColors at h
  dsimp only at h
  cases hc : packRows (rows L (p.1/128)) with
  | none => simp [hc] at h
  | some colors =>
    simp only [hc,useMatrix_apply] at h
    obtain ⟨hm,hpair⟩ := packRows_sound _ _ hc
    obtain ⟨hrequired, ht⟩ := Bool.and_eq_true_iff.mp h
    unfold E19StarOutsideLastPlans.checkPlan
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,List.all_eq_true.mpr ?_⟩
    · unfold E19StarPairMaskCache.accept E19StarPairAvailabilityTable.verify
      simpa [hpair,requiredOK] using hrequired
    intro w hw
    obtain ⟨hdisjoint, havailable⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht w hw)
    unfold E19StarOutsideLastExtension.lastFits
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun r hr => decide_eq_true_eq.mpr
      (agreeOfDisjoint _ (w/16,w%16) (hm ▸ beq_iff_eq.mp hdisjoint) r hr)),?_⟩
    exact lastAvailableFast_sound L ix (w/16) (w%16) havailable

private def checkPlans (L : List Nat) (plans : List Plan) : Bool :=
  useMatrix (matrix L) fun M => plans.all (planWithColors L M)

theorem checkPlans_sound (L : List Nat) (plans : List Plan)
    (h : checkPlans L plans = true) :
    plans.all (E19StarOutsideLastPlans.checkPlan L) = true := by
  unfold checkPlans at h
  rw [useMatrix_apply] at h
  exact List.all_eq_true.mpr fun p hp => plan_sound L p (List.all_eq_true.mp h p hp)

end E19StarOutsideBitPlanMatrix


end

section

/-! Share a prefix coloring across several pairs of final blocks. -/

open E19StarPairAvailabilityCert (agree check)
open E19StarOutsideLastPlans (Plan checkPlan prefix_certificate)
open E19StarOutsideLastMatrix (checkPlans checkPlans_eq)
open E19StarOutsideLastExtension (extendTwo lastFits)

namespace E19StarOutsideLastTwoPlans

private abbrev PlanPair := Nat × List (Nat × Nat)

private def flatten (p : PlanPair) : Plan :=
  (p.1,(p.2.flatMap fun (x,y) => [x,y]).dedup)

private def checkPairs (L : List Nat) (plans : List PlanPair) : Bool :=
  checkPlans L (plans.map flatten) &&
    plans.all (fun p => p.2.all (fun (x,y) => decide (agree (x/16,x%16) (y/16,y%16))))

theorem verified (L : List Nat) (plans : List PlanPair) (h : checkPairs L plans = true)
    {p : PlanPair} (hp : p ∈ plans) {x y : Nat} (hxy : (x,y) ∈ p.2) :
    ∃ f g c, check (L ++ [x/16,y/16]) f g c = true := by
  unfold checkPairs at h
  rw [checkPlans_eq] at h
  obtain ⟨hplans,hseparate⟩ := Bool.and_eq_true_iff.mp h
  have hagree := decide_eq_true_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hseparate _ hp) _ hxy)
  have hp' := List.all_eq_true.mp hplans (flatten p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  let labels := E19StarPointMaps128.maps[p.1%128]!
  change (E19StarPairMaskCache.accept L p.1 &&
    (flatten p).2.all (fun w => lastFits L labels.1 labels.2 (p.1/128) (w/16) (w%16))) = true at hp'
  obtain ⟨hcolor,hlast⟩ := Bool.and_eq_true_iff.mp hp'
  have hx : x ∈ (flatten p).2 := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(x,y),hxy,by simp⟩)
  have hy : y ∈ (flatten p).2 := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(x,y),hxy,by simp⟩)
  obtain ⟨c,hc⟩ := extendTwo (prefix_certificate L p.1 hcolor)
    (List.all_eq_true.mp hlast _ hx) (List.all_eq_true.mp hlast _ hy) hagree
  exact ⟨labels.1,labels.2,c,hc⟩

end E19StarOutsideLastTwoPlans

end

section

/-! Verify inside-star layouts from fixed prefix colorings and two appended low blocks. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open Finset
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarLayoutOrder (weight)
open E19StarOutsideMaskMap (mapMask)
open E19StarOutsideLastTwoPlans (PlanPair checkPairs verified)

namespace E19StarInsideZeroPairCoverage

private theorem sortedMasks_eq (xs : List Nat) :
    xs.dedup.insertionSort (· ≤ ·) = xs.toFinset.sort (· ≤ ·) := by
  have hp := List.perm_insertionSort (r := (· ≤ ·)) xs.dedup
  have hnd : (xs.dedup.insertionSort (· ≤ ·)).Nodup := hp.nodup_iff.mpr xs.nodup_dedup
  have hs : (xs.dedup.insertionSort (· ≤ ·)).SortedLT :=
    (List.pairwise_insertionSort _ _).sortedLE.sortedLT_of_nodup hnd
  exact hs.eq_of_mem_iff (sortedLT_sort _) (fun m => by
    rw [hp.mem_iff,List.mem_dedup,mem_sort,List.mem_toFinset])

theorem skip_false (xs : List Nat) (i : Nat)
    (h : E19StarFastMaskMap.skip xs i = true) (hmin : prefixOK xs = true) : False := by
  rw [E19StarFastMaskMap.skip_eq] at h
  obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
  have hc := E19StarInsideCodeIndex.code_mem i (Nat.blt_eq.mp hi)
  have hle := Nat.ble_eq.mp (List.all_eq_true.mp hmin _ hc)
  change Nat.blt
    (weight ((xs.map (mapMask (E19StarInsideCodeIndex.codeAt i))).dedup.insertionSort (· ≤ ·)))
    (weight xs) = true at hs
  rw [sortedMasks_eq] at hs
  exact Nat.not_lt_of_ge hle (Nat.blt_eq.mp hs)


private def masks : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| masks xs

private theorem masks_mem (xs : List Nat) (b : Nat) :
    (masks xs).testBit b = true ↔ b ∈ xs := by
  induction xs with
  | nil => simp [masks]
  | cons x xs ih =>
    simp only [masks,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def claimsFor (plans : List PlanPair) (a : Nat) : List Nat :=
  plans.flatMap (fun p =>
    p.2.filterMap (fun (x,y) => if x/16 = a then some (y/16) else none))

private theorem soundClaim (L : List Nat) (plans : List PlanPair)
    (h : checkPairs L plans = true) {a b : Nat} (hb : b ∈ claimsFor plans a) :
    ∃ f g c, E19StarPairAvailabilityCert.check (L ++ [a,b]) f g c = true := by
  obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨⟨x,y⟩,hxy,he⟩ := List.mem_filterMap.mp hb
  by_cases hx : x/16 = a
  · have hy : y/16 = b := by simpa [hx] using he
    simpa only [hx,hy] using verified L plans h hp hxy
  · simp [hx] at he

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def checkLast (base initial pool : List Nat) (a : Nat)
    (claims : Nat) (rejections : List Nat) : Bool :=
  zipAll (fun b r => claims.testBit b ||
    if r = 0 then !E19StarDegreeMask.check (base ++ (initial ++ [a,b]))
    else if Nat.ble 4096 r then
      E19StarPairMaskCache.accept (base ++ (initial ++ [a,b])) (r-4096)
    else E19StarFastMaskMap.skip (initial ++ [a,b]) (r-1)) pool rejections

private def accept (base initial pool : List Nat) (plans : List PlanPair)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPairs (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (next pool a) a (masks (claimsFor plans a)) rejects)
      pool steps

private theorem last_of_grow (base initial pool : List Nat) (plans : List PlanPair)
    (a : Nat) (r : List Nat) (hp : checkPairs (base ++ initial) plans = true)
    (h : checkLast base initial pool a (masks (claimsFor plans a)) r = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 1 (initial ++ [a]) pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hG
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK ((initial ++ [a]) ++ [b]) then
    [(initial ++ [a]) ++ [b]] else []) at hr
  simp only [List.append_assoc,List.singleton_append] at hr
  by_cases ht : prefixOK (initial ++ [a,b]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst G
    unfold checkLast at h
    obtain ⟨code,hcode⟩ := zipAll_exists _ _ _ h hb
    rcases Bool.or_eq_true_iff.mp hcode with hclaim | hskip
    · simpa only [List.append_assoc] using soundClaim (base ++ initial) plans hp
        ((masks_mem _ _).mp hclaim)
    · by_cases hz : code = 0
      · rw [if_pos hz,← E19StarDegreeMask.inside_eq,ha] at hskip
        contradiction
      · rw [if_neg hz] at hskip
        by_cases hf : Nat.ble 4096 code = true
        · rw [if_pos hf] at hskip
          exact ⟨_,_,_,E19StarOutsideLastPlans.prefix_certificate _ _ hskip⟩
        · rw [if_neg hf] at hskip
          exact (skip_false _ _ hskip ht).elim
  · simp [ht] at hr

theorem sound (base initial pool : List Nat) (plans : List PlanPair)
    (steps : List (Sum Nat (List Nat))) (h : accept base initial pool plans steps = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 2 initial pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (2 : Nat) = 1+1 from rfl,grow] at hG
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (initial ++ [a]) then
    grow (prefixOK) 1 (initial ++ [a]) (next pool a) else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true] at hr
    unfold accept at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects => exact last_of_grow base initial (next pool a) plans a rejects hp hstep hr ha
  · simp [ht] at hr

end E19StarInsideZeroPairCoverage

end

section

/-! Verify inside-star prefixes before applying two-block plans. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarOutsideLastTwoPlans (PlanPair)
open E19StarInsideZeroPairCoverage (accept sound skip_false)

namespace E19StarInsideZeroPairTree

private inductive Tree where
  | skip : Nat → Tree
  | finish : List PlanPair → List (Sum Nat (List Nat)) → Tree
  | branch : List Tree → Tree

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def check (base : List Nat) (n : Nat) :
    List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish plans steps => accept base initial pool plans steps
      | .branch _ => false)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
          zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    n

theorem verified (base : List Nat) (n : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base n initial pool tree = true)
    (hmin : prefixOK initial = true) {G : List Nat}
    (hG : G ∈ grow (prefixOK) (n+2) initial pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction n generalizing initial pool tree G with
  | zero =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish plans steps => exact sound base initial pool plans steps h hG ha
    | branch children => contradiction
  | succ n ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish plans steps => contradiction
    | branch children =>
      rw [show n + 1 + 2 = n + 2 + 1 by omega,grow] at hG
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hG
      change G ∈ (if prefixOK (initial ++ [a]) then
        grow (prefixOK) (n+2) (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · simp only [ht,if_true] at hr
        have hc : zipAll (fun b t => check base n (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,htree⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ htree ht hr ha
      · simp [ht] at hr

end E19StarInsideZeroPairTree

end

section

/-! Split the normalized zero-degree layouts at the next low mask. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible start)
open E19StarInsidePrefixSearch (prefixOK pruned)
open E19StarInsideFreeLayouts (lowPool highPool cover_of_pruned)
open E19StarInsideLayoutCount (freeDegree)
open E19StarInsidePairCoverage (Good)
open E19StarInsideZeroPairTree (Tree check verified)
open E19StarInsideZeroPairCoverage (skip_false)

namespace E19StarInsideZeroPairPrefix

private def next (pool : List Nat) (m : Nat) : List Nat :=
  pool.filter fun b => Nat.blt m b && compatible m b

private def remaining (xs : List Nat) : List Nat :=
  xs.foldl next lowPool

private def concreteLow : List Nat :=
  [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem concreteLow_eq : concreteLow = lowPool := by
  decide +kernel

private def concreteRemaining (xs : List Nat) : List Nat :=
  xs.foldl next concreteLow

private theorem concreteRemaining_eq (xs : List Nat) :
    concreteRemaining xs = remaining xs := by
  simp only [concreteRemaining,remaining,concreteLow_eq]

private theorem remaining_snoc (xs : List Nat) (m : Nat) :
    remaining (xs ++ [m]) = next (remaining xs) m := by
  simp [remaining,List.foldl_append]

private def Need (depth : Nat) (xs : List Nat) : Prop :=
  prefixOK xs = true → ∀ G ∈ grow prefixOK (depth+2) xs (remaining xs),
    admissible (start ++ G) = true → Good (start ++ G)

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, packed => packed % (2^width) :: words width n (packed >>> width)

private def unpack (width : Nat) (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,packed) => words width n packed

private def finishPacked (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,(unpack 34 chunks).map
    (fun w => (w%131072,w/131072)))) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkTree (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  check start depth xs (concreteRemaining xs) (tree Tree Tree.skip finishPacked Tree.branch)

theorem of_tree (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkTree depth xs tree = true) :
    Need depth xs := by
  intro hp G hG ha
  rw [checkTree,concreteRemaining_eq] at checked
  exact Or.inr (verified _ _ _ _ _ checked hp hG ha)

private def childCheck (xs selected : List Nat) (m code : Nat) : Bool :=
  if code = 0 then selected.contains m else E19StarFastMaskMap.skip (xs ++ [m]) (code-1)

theorem of_children (depth : Nat) (xs selected steps : List Nat)
    (checked : zipAll (childCheck xs selected) (concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Need depth (xs ++ [m])) : Need (depth+1) xs := by
  intro _ G hG ha
  rw [show depth+1+2 = depth+2+1 by omega,grow] at hG
  obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK (depth+2) (xs ++ [m]) (next (remaining xs) m) else []) at hG
  by_cases hp : prefixOK (xs ++ [m]) = true
  · rw [if_pos hp,← remaining_snoc] at hG
    rw [concreteRemaining_eq] at checked
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ checked hm
    by_cases hz : r = 0
    · have hk : m ∈ selected := List.contains_iff_mem.mp (by simpa [childCheck,hz] using hr)
      exact children m hk hp G hG ha
    · have hs : E19StarFastMaskMap.skip (xs ++ [m]) (r-1) = true := by
        simpa only [childCheck,if_neg hz] using hr
      exact (skip_false _ _ hs hp).elim
  · simp [hp] at hG

set_option maxRecDepth 20000 in
theorem cover_zero (depth : Nat) (h : Need depth []) :
    ∀ G ∈ (pruned (depth+2)).filter admissible, freeDegree G = 0 → Good G := by
  intro G hG hd
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hG
  obtain ⟨lo,hlo,_,R,hR,he⟩ := cover_of_pruned hm hd
  have hr : R = lo := List.mem_singleton.mp hR
  subst R
  subst G
  have hnil : prefixOK [] = true := List.all_eq_true.mpr (fun _ _ => rfl)
  rw [Nat.sub_zero] at hlo
  exact h hnil lo hlo ha

end E19StarInsideZeroPairPrefix

end

end E19StarZeroBridge13

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem zero_path_spec : ∃ C : Nat → List Nat → Prop, ∀ d xs, C d xs = E19StarZeroBridge13.E19StarInsideZeroPairPrefix.Need d xs :=
  ⟨E19StarZeroBridge13.E19StarInsideZeroPairPrefix.Need, fun _ _ => rfl⟩

theorem zero_path_of_tree (d : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideZeroPairPrefix.checkTree d xs tree = true) : Classical.choose zero_path_spec d xs :=
  (Classical.choose_spec zero_path_spec d xs).mpr (E19StarZeroBridge13.E19StarInsideZeroPairPrefix.of_tree d xs tree checked)

theorem zero_path_of_children (d : Nat) (xs selected steps : List Nat)
    (checked : E19StarZeroBridge13.E19H3SmallTables.zipAll (E19StarZeroBridge13.E19StarInsideZeroPairPrefix.childCheck xs selected)
      (E19StarZeroBridge13.E19StarInsideZeroPairPrefix.concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Classical.choose zero_path_spec d (xs ++ [m])) :
    Classical.choose zero_path_spec (d+1) xs :=
  (Classical.choose_spec zero_path_spec (d+1) xs).mpr
    (E19StarZeroBridge13.E19StarInsideZeroPairPrefix.of_children d xs selected steps checked
      (fun m hm => (Classical.choose_spec zero_path_spec d (xs ++ [m])).mp (children m hm)))

set_option maxRecDepth 18000 in
theorem close_zero (h : Classical.choose zero_path_spec 6 []) : H1 := by
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideZeroPairPrefix.cover_zero 6 ((Classical.choose_spec zero_path_spec 6 []).mp h) G hg hd

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace E19StarZeroBridge13

section

/- Verify inside-star layouts from fixed prefix colorings and two appended low blocks. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open Finset
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarLayoutOrder (weight)
open E19StarOutsideMaskMap (mapMask)
open E19StarOutsideLastTwoPlans (PlanPair checkPairs verified)


/- Certify a single free-point occurrence in the final triple. -/

namespace E19StarInsideZeroPairCoverage

open E19StarInsideFreeLayouts (highPool)

private def highMasks : List Nat :=
  [4106, 4108, 4114, 4116, 4130, 4132, 4136, 4144, 4162, 4164, 4168, 4176, 4226, 4228, 4232, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem highMasks_eq :
    highMasks = E19StarInsideEnumeration.pool.filter (fun b => b.testBit 12) := by
  decide +kernel

private def highRemaining (lo : List Nat) : List Nat :=
  highMasks.filter (fun m => lo.all (fun b => Nat.blt b m && compatible b m))

theorem highRemaining_eq (lo : List Nat) : highRemaining lo = highPool lo := by
  simp only [highRemaining,highMasks_eq,highPool,List.filter_filter, Bool.and_comm]

private def acceptOne (base initial pool : List Nat) (plans : List PlanPair)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPairs (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (highRemaining (initial ++ [a])) a
          (masks (claimsFor plans a)) rejects)
      pool steps

theorem soundOne (base initial pool : List Nat) (plans : List PlanPair)
    (steps : List (Sum Nat (List Nat))) (h : acceptOne base initial pool plans steps = true)
    {lo G : List Nat} (hlo : lo ∈ grow prefixOK 1 initial pool)
    (hG : G ∈ grow prefixOK 1 lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hlo
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
  change lo ∈ (if prefixOK (initial ++ [a]) then [initial ++ [a]] else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst lo
    unfold acceptOne at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects =>
      rw [highRemaining_eq] at hstep
      exact last_of_grow base initial (highPool (initial ++ [a])) plans a rejects hp hstep hG ha
  · simp [ht] at hr

end E19StarInsideZeroPairCoverage

end

section

/- Check certificates with one or two final triples on the free point. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarOutsideLastTwoPlans (PlanPair)
open E19StarInsideZeroPairCoverage (accept acceptOne sound soundOne skip_false highRemaining highRemaining_eq)

namespace E19StarInsideOneTwoTree

private inductive Tree where
  | skip : Nat → Tree
  | finish : List PlanPair → List (Sum Nat (List Nat)) → Tree
  | branch : List Tree → Tree

private def lowTail (two : Bool) : Nat := if two then 0 else 1

private def highTail (two : Bool) : Nat := if two then 2 else 1

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def check (base : List Nat) (two : Bool) (depth : Nat) :
    List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish plans steps =>
        if two then accept base initial (highRemaining initial) plans steps
        else acceptOne base initial pool plans steps
      | .branch _ => false)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    depth

theorem verified (base : List Nat) (two : Bool) (depth : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base two depth initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK (depth + lowTail two) initial pool)
    (hG : G ∈ grow prefixOK (highTail two) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction depth generalizing initial pool tree lo G with
  | zero =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish plans steps =>
      cases two with
      | false => exact soundOne base initial pool plans steps h hlo hG ha
      | true =>
        have he : lo = initial := List.mem_singleton.mp hlo
        subst lo
        change accept base initial (highRemaining initial) plans steps = true at h
        rw [highRemaining_eq] at h
        exact sound base initial (highPool initial) plans steps h hG ha
    | branch children => contradiction
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      rw [show k + 1 + lowTail two = k + lowTail two + 1 by omega,grow] at hlo
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK (k + lowTail two) (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · simp only [ht,if_true] at hr
        have hc : zipAll (fun b t => check base two k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideOneTwoTree

end

section

/- Split the normalized one- and two-degree layouts at the next low mask. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible start)
open E19StarInsidePrefixSearch (prefixOK pruned)
open E19StarInsideFreeLayouts (lowPool highPool cover_of_pruned)
open E19StarInsideLayoutCount (freeDegree)
open E19StarInsidePairCoverage (Good)
open E19StarInsideOneTwoTree (Tree check verified lowTail highTail)
open E19StarInsideZeroPairCoverage (skip_false)

namespace E19StarInsideOneTwoPrefix

private def next (pool : List Nat) (m : Nat) : List Nat :=
  pool.filter fun b => Nat.blt m b && compatible m b

private def remaining (xs : List Nat) : List Nat :=
  xs.foldl next lowPool

private def concreteLow : List Nat :=
  [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem concreteLow_eq : concreteLow = lowPool := by
  decide +kernel

private def concreteRemaining (xs : List Nat) : List Nat :=
  xs.foldl next concreteLow

private theorem concreteRemaining_eq (xs : List Nat) :
    concreteRemaining xs = remaining xs := by
  simp only [concreteRemaining,remaining,concreteLow_eq]

private theorem remaining_snoc (xs : List Nat) (m : Nat) :
    remaining (xs ++ [m]) = next (remaining xs) m := by
  simp [remaining,List.foldl_append]

private def Need (two : Bool) (depth : Nat) (xs : List Nat) : Prop :=
  prefixOK xs = true → ∀ lo ∈ grow prefixOK (depth + lowTail two) xs (remaining xs),
    ∀ G ∈ grow prefixOK (highTail two) lo (highPool lo),
      admissible (start ++ G) = true → Good (start ++ G)

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, packed => packed % (2^width) :: words width n (packed >>> width)

private def unpack (width : Nat) (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,packed) => words width n packed

private def finishPacked (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,(unpack 34 chunks).map
    (fun w => (w%131072,w/131072)))) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkTree (two : Bool) (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  check start two depth xs (concreteRemaining xs) (tree Tree Tree.skip finishPacked Tree.branch)

theorem of_tree (two : Bool) (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkTree two depth xs tree = true) :
    Need two depth xs := by
  intro hp lo hlo G hG ha
  rw [checkTree,concreteRemaining_eq] at checked
  exact Or.inr (verified _ _ _ _ _ _ checked hp hlo hG ha)

private def childCheck (xs selected : List Nat) (m code : Nat) : Bool :=
  if code = 0 then selected.contains m else E19StarFastMaskMap.skip (xs ++ [m]) (code-1)

theorem of_children (two : Bool) (depth : Nat) (xs selected steps : List Nat)
    (checked : zipAll (childCheck xs selected) (concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Need two depth (xs ++ [m])) : Need two (depth+1) xs := by
  intro _ lo hlo G hG ha
  rw [show depth+1+lowTail two = depth+lowTail two+1 by omega,grow] at hlo
  obtain ⟨m,hm,hlo⟩ := List.mem_flatMap.mp hlo
  change lo ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK (depth+lowTail two) (xs ++ [m]) (next (remaining xs) m) else []) at hlo
  by_cases hp : prefixOK (xs ++ [m]) = true
  · rw [if_pos hp,← remaining_snoc] at hlo
    rw [concreteRemaining_eq] at checked
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ checked hm
    by_cases hz : r = 0
    · have hk : m ∈ selected := List.contains_iff_mem.mp (by simpa [childCheck,hz] using hr)
      exact children m hk hp lo hlo G hG ha
    · have hs : E19StarFastMaskMap.skip (xs ++ [m]) (r-1) = true := by
        simpa only [childCheck,if_neg hz] using hr
      exact (skip_false _ _ hs hp).elim
  · simp [hp] at hlo

set_option maxRecDepth 20000 in
theorem cover (two : Bool) (depth : Nat) (h : Need two depth []) :
    ∀ G ∈ (pruned (depth+2)).filter admissible, freeDegree G = highTail two → Good G := by
  intro G hG hd
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hG
  obtain ⟨lo,hlo,_,R,hR,he⟩ := cover_of_pruned hm hd
  subst G
  have hnil : prefixOK [] = true := List.all_eq_true.mpr (fun _ _ => rfl)
  have hdepth : depth + 2 - highTail two = depth + lowTail two := by
    cases two <;> simp [highTail,lowTail] <;> omega
  rw [hdepth] at hlo
  exact h hnil lo hlo R hR ha

end E19StarInsideOneTwoPrefix

end

end E19StarZeroBridge13

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem one_path_spec : ∃ C : Nat → List Nat → Prop, ∀ d xs, C d xs = E19StarZeroBridge13.E19StarInsideOneTwoPrefix.Need false d xs :=
  ⟨E19StarZeroBridge13.E19StarInsideOneTwoPrefix.Need false, fun _ _ => rfl⟩

theorem one_path_of_tree (d : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideOneTwoPrefix.checkTree false d xs tree = true) :
    Classical.choose one_path_spec d xs :=
  (Classical.choose_spec one_path_spec d xs).mpr (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.of_tree false d xs tree checked)

theorem one_path_of_children (d : Nat) (xs selected steps : List Nat)
    (checked : E19StarZeroBridge13.E19H3SmallTables.zipAll (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.childCheck xs selected)
      (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Classical.choose one_path_spec d (xs ++ [m])) :
    Classical.choose one_path_spec (d+1) xs :=
  (Classical.choose_spec one_path_spec (d+1) xs).mpr
    (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.of_children false d xs selected steps checked
      (fun m hm => (Classical.choose_spec one_path_spec d (xs ++ [m])).mp (children m hm)))

set_option maxRecDepth 18000 in
theorem close_one (h : Classical.choose one_path_spec 6 []) : H2 := by
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideOneTwoPrefix.cover false 6
    ((Classical.choose_spec one_path_spec 6 []).mp h) G hg hd

theorem two_path_spec : ∃ C : Nat → List Nat → Prop, ∀ d xs, C d xs = E19StarZeroBridge13.E19StarInsideOneTwoPrefix.Need true d xs :=
  ⟨E19StarZeroBridge13.E19StarInsideOneTwoPrefix.Need true, fun _ _ => rfl⟩

theorem two_path_of_tree (d : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideOneTwoPrefix.checkTree true d xs tree = true) :
    Classical.choose two_path_spec d xs :=
  (Classical.choose_spec two_path_spec d xs).mpr (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.of_tree true d xs tree checked)

theorem two_path_of_children (d : Nat) (xs selected steps : List Nat)
    (checked : E19StarZeroBridge13.E19H3SmallTables.zipAll (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.childCheck xs selected)
      (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Classical.choose two_path_spec d (xs ++ [m])) :
    Classical.choose two_path_spec (d+1) xs :=
  (Classical.choose_spec two_path_spec (d+1) xs).mpr
    (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.of_children true d xs selected steps checked
      (fun m hm => (Classical.choose_spec two_path_spec d (xs ++ [m])).mp (children m hm)))

set_option maxRecDepth 18000 in
theorem close_two (h : Classical.choose two_path_spec 6 []) : H3 := by
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideOneTwoPrefix.cover true 6
    ((Classical.choose_spec two_path_spec 6 []).mp h) G hg hd

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace E19StarZeroBridge13

section

/- Check the last two free-point triples after low and high prefix choices. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarInsideZeroPairCoverage (highRemaining highRemaining_eq skip_false)
open E19StarInsideOneTwoTree (Tree)

namespace E19StarInsideMixedPairTree

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private theorem highPool_snoc (xs : List Nat) (a : Nat) :
    highPool (xs ++ [a]) = next (highPool xs) a := by
  unfold highPool next
  simp only [List.filter_filter,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  congr 1
  funext b
  ac_rfl

private theorem split_last_two (high : Nat) (xs : List Nat) {G : List Nat}
    (h : G ∈ grow prefixOK (high+2) xs (highPool xs)) :
    ∃ mid ∈ grow prefixOK high xs (highPool xs),
      G ∈ grow prefixOK 2 mid (highPool mid) := by
  induction high generalizing xs with
  | zero => exact ⟨xs,List.mem_singleton.mpr rfl,h⟩
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,grow] at h
    obtain ⟨m,hm,ht⟩ := List.mem_flatMap.mp h
    change G ∈ (if prefixOK (xs ++ [m]) then
      grow prefixOK (n+2) (xs ++ [m]) (next (highPool xs) m) else []) at ht
    by_cases hp : prefixOK (xs ++ [m]) = true
    · rw [if_pos hp,← highPool_snoc] at ht
      obtain ⟨mid,hmid,hG⟩ := ih (xs ++ [m]) ht
      refine ⟨mid,List.mem_flatMap.mpr ⟨m,hm,?_⟩,hG⟩
      change mid ∈ (if prefixOK (xs ++ [m]) then
        grow prefixOK n (xs ++ [m]) (next (highPool xs) m) else [])
      simpa only [if_pos hp,← highPool_snoc] using hmid
    · simp [hp] at ht

private def check (base : List Nat) (high low : Nat) : List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial _ tree => E19StarInsideOneTwoTree.check
      base true high initial (highRemaining initial) tree)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    low

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem verified (base : List Nat) (high low : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base high low initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK low initial pool)
    (hG : G ∈ grow prefixOK (high+2) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction low generalizing initial pool tree lo G with
  | zero =>
    have he : lo = initial := List.mem_singleton.mp hlo
    subst lo
    obtain ⟨mid,hmid,hG⟩ := split_last_two high initial hG
    change E19StarInsideOneTwoTree.check base true high initial (highRemaining initial) tree = true at h
    rw [highRemaining_eq] at h
    exact E19StarInsideOneTwoTree.verified base true high initial (highPool initial) tree h hmin
      (by simpa [E19StarInsideOneTwoTree.lowTail] using hmid) hG ha
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK k (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · rw [if_pos ht] at hr
        have hc : zipAll (fun b t => check base high k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideMixedPairTree

end

section

/- Split the star certificates at the next low or high mask. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible start)
open E19StarInsidePrefixSearch (prefixOK pruned)
open E19StarInsideFreeLayouts (lowPool highPool cover_of_pruned)
open E19StarInsideLayoutCount (freeDegree)
open E19StarInsidePairCoverage (Good)
open E19StarInsideOneTwoTree (Tree)
open E19StarInsideMixedPairTree (check verified)
open E19StarInsideZeroPairCoverage (skip_false highRemaining highRemaining_eq)

namespace E19StarInsideMixedPairPrefix

private def next (pool : List Nat) (m : Nat) : List Nat :=
  pool.filter fun b => Nat.blt m b && compatible m b

private def remaining (xs : List Nat) : List Nat :=
  xs.foldl next lowPool

private def concreteLow : List Nat :=
  [42, 44, 50, 52, 74, 76, 82, 84, 138, 140, 146, 148, 162, 164, 168, 176, 194, 196, 200, 208, 266, 268, 274, 276, 290, 292, 296, 304, 322, 324, 328, 336, 522, 524, 530, 532, 546, 548, 552, 560, 578, 580, 584, 592, 642, 644, 648, 656, 672, 704, 770, 772, 776, 784, 800, 832, 1034, 1036, 1042, 1044, 1058, 1060, 1064, 1072, 1090, 1092, 1096, 1104, 1154, 1156, 1160, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2088, 2096, 2120, 2128, 2184, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem concreteLow_eq : concreteLow = lowPool := by
  decide +kernel

private def concreteRemaining (xs : List Nat) : List Nat :=
  xs.foldl next concreteLow

private theorem concreteRemaining_eq (xs : List Nat) :
    concreteRemaining xs = remaining xs := by
  simp only [concreteRemaining,remaining,concreteLow_eq]

private theorem remaining_snoc (xs : List Nat) (m : Nat) :
    remaining (xs ++ [m]) = next (remaining xs) m := by
  simp [remaining,List.foldl_append]

private def Need (low high : Nat) (xs : List Nat) : Prop :=
  prefixOK xs = true → ∀ lo ∈ grow prefixOK low xs (remaining xs),
    ∀ G ∈ grow prefixOK (high+2) lo (highPool lo),
      admissible (start ++ G) = true → Good (start ++ G)

private def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, packed => packed % (2^width) :: words width n (packed >>> width)

private def unpack (width : Nat) (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,packed) => words width n packed

private def finishPacked (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,(unpack 34 chunks).map
    (fun w => (w%131072,w/131072)))) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkTree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  check start high low xs (concreteRemaining xs) (tree Tree Tree.skip finishPacked Tree.branch)

theorem of_tree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkTree low high xs tree = true) :
    Need low high xs := by
  intro hp lo hlo G hG ha
  rw [checkTree,concreteRemaining_eq] at checked
  exact Or.inr (verified _ _ _ _ _ _ checked hp hlo hG ha)

private def childCheck (xs selected : List Nat) (m code : Nat) : Bool :=
  if code = 0 then selected.contains m else E19StarFastMaskMap.skip (xs ++ [m]) (code-1)

theorem of_low_children (low high : Nat) (xs selected steps : List Nat)
    (checked : zipAll (childCheck xs selected) (concreteRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Need low high (xs ++ [m])) : Need (low+1) high xs := by
  intro _ lo hlo G hG ha
  rw [grow] at hlo
  obtain ⟨m,hm,hlo⟩ := List.mem_flatMap.mp hlo
  change lo ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK low (xs ++ [m]) (next (remaining xs) m) else []) at hlo
  by_cases hp : prefixOK (xs ++ [m]) = true
  · rw [if_pos hp,← remaining_snoc] at hlo
    rw [concreteRemaining_eq] at checked
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ checked hm
    by_cases hz : r = 0
    · have hk : m ∈ selected := List.contains_iff_mem.mp (by simpa [childCheck,hz] using hr)
      exact children m hk hp lo hlo G hG ha
    · have hs : E19StarFastMaskMap.skip (xs ++ [m]) (r-1) = true := by
        simpa only [childCheck,if_neg hz] using hr
      exact (skip_false _ _ hs hp).elim
  · simp [hp] at hlo

private theorem highPool_snoc (xs : List Nat) (m : Nat) :
    highPool (xs ++ [m]) = next (highPool xs) m := by
  unfold highPool next
  simp only [List.filter_filter,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  congr 1
  funext b
  ac_rfl

set_option maxRecDepth 18000 in
theorem of_high_children (high : Nat) (xs selected steps : List Nat)
    (checked : zipAll (childCheck xs selected) (highRemaining xs) steps = true)
    (children : ∀ m ∈ selected, Need 0 high (xs ++ [m])) : Need 0 (high+1) xs := by
  intro _ lo hlo G hG ha
  have he : lo = xs := List.mem_singleton.mp hlo
  subst lo
  rw [show high+1+2 = high+2+1 by omega,grow] at hG
  obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (xs ++ [m]) then
    grow prefixOK (high+2) (xs ++ [m]) (next (highPool xs) m) else []) at hG
  by_cases hp : prefixOK (xs ++ [m]) = true
  · rw [if_pos hp,← highPool_snoc] at hG
    rw [highRemaining_eq] at checked
    obtain ⟨r,hr⟩ := zipAll_exists _ _ _ checked hm
    by_cases hz : r = 0
    · have hk : m ∈ selected := List.contains_iff_mem.mp (by simpa [childCheck,hz] using hr)
      exact children m hk hp _ (List.mem_singleton.mpr rfl) G hG ha
    · have hs : E19StarFastMaskMap.skip (xs ++ [m]) (r-1) = true := by
        simpa only [childCheck,if_neg hz] using hr
      exact (skip_false _ _ hs hp).elim
  · simp [hp] at hG

set_option maxRecDepth 20000 in
theorem cover (low high : Nat) (h : Need low high []) :
    ∀ G ∈ (pruned (low+high+2)).filter admissible, freeDegree G = high+2 → Good G := by
  intro G hG hd
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hG
  obtain ⟨lo,hlo,_,R,hR,he⟩ := cover_of_pruned hm hd
  subst G
  have hnil : prefixOK [] = true := List.all_eq_true.mpr (fun _ _ => rfl)
  rw [show low+high+2-(high+2) = low by omega] at hlo
  exact h hnil lo hlo R hR ha


private def boundedCheck (k : Nat) (xs : List Nat) (p : Nat) : Bool :=
  let P := start ++ xs
  P.all (fun b => Nat.blt b 8192) && E19StarPrefixBoundedColor.checked k P p

private theorem fold_sublist (xs pool : List Nat) : xs.foldl next pool ⊆ pool := by
  induction xs generalizing pool with
  | nil => exact fun _ hm => hm
  | cons a rest ih =>
    intro x hx
    exact List.mem_of_mem_filter (ih (next pool a) hx)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem of_bounded (low high k : Nat) (xs : List Nat) (p : Nat)
    (hk : k + low + high + 2 ≤ 13) (h : boundedCheck k xs p = true) :
    Need low high xs := by
  intro _ lo hlo G hG _
  obtain ⟨a,ha,hal,hap,_,_,_⟩ := E19StarGrowSound.selections hlo
  subst lo
  obtain ⟨b,hb,hbl,hbp,_,_,_⟩ := E19StarGrowSound.selections hG
  subst G
  have hcap (m : Nat) (hm : m ∈ E19StarInsideEnumeration.pool) : m < 8192 := by
    rw [E19StarInsideEnumeration.pool_eq] at hm
    exact List.mem_range.mp (List.mem_of_mem_filter hm)
  have htail (m : Nat) (hm : m ∈ a ++ b) : m < 8192 := by
    rcases List.mem_append.mp hm with hm | hm
    · have hx := fold_sublist xs lowPool (hap _ hm)
      unfold lowPool at hx
      exact hcap _ (List.mem_of_mem_filter hx)
    · have hx := hbp _ hm
      unfold highPool at hx
      exact hcap _ (List.mem_of_mem_filter hx)
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  have hstart (m : Nat) (hm : m ∈ start ++ xs) : m < 8192 :=
    Nat.blt_eq.mp (List.all_eq_true.mp hp _ hm)
  have hlen : k + (a ++ b).length ≤ 13 := by
    rw [List.length_append,hal,hbl]
    omega
  have result := E19StarPrefixBoundedColor.extend k (start ++ xs) (a ++ b) p hlen hstart htail hc
  exact Or.inl (by simpa only [List.append_assoc] using result)

end E19StarInsideMixedPairPrefix

end

section
/- Verify inside-star layouts from fixed prefix colorings and two appended low blocks. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open Finset
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarLayoutOrder (weight)
open E19StarOutsideMaskMap (mapMask)
open E19StarOutsideLastPlans (Plan prefix_certificate)
open E19StarOutsideLastMatrix (checkPlans checkPlans_eq)
open E19StarOutsideLastExtension (extendTwo lastFits)
open E19StarPairAvailabilityCert (agree check)

namespace E19StarInsideChoiceCoverage

open E19StarInsideZeroPairCoverage (skip_false)

private def masks : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| masks xs

private theorem masks_mem (xs : List Nat) (b : Nat) :
    (masks xs).testBit b = true ↔ b ∈ xs := by
  induction xs with
  | nil => simp [masks]
  | cons x xs ih =>
    simp only [masks,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def claimsFrom (p : Plan) (a : Nat) : List Nat :=
  let cs := (p.2.filter fun x => x / 16 == a).map (· % 16)
  if cs.isEmpty then []
  else p.2.filterMap fun y =>
    if cs.any (fun c => decide (agree (a,c) (y/16,y%16))) then some (y/16) else none

private theorem coveredFrom (p : Plan) (a b : Nat) (h : b ∈ claimsFrom p a) :
    ∃ x ∈ p.2, ∃ y ∈ p.2, x/16 = a ∧ y/16 = b ∧ agree (x/16,x%16) (y/16,y%16) := by
  unfold claimsFrom at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨y,hy,hb⟩ := List.mem_filterMap.mp h
    split at hb
    next hs =>
      obtain ⟨c,hc,hagree⟩ := List.any_eq_true.mp hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      obtain ⟨hx,hxa⟩ := List.mem_filter.mp hx
      have hxa' : x/16 = a := beq_iff_eq.mp hxa
      exact ⟨x,hx,y,hy,hxa',Option.some.inj hb,
        hxa' ▸ decide_eq_true_eq.mp hagree⟩
    next => contradiction

private theorem soundClaim (L : List Nat) (plans : List Plan)
    (h : checkPlans L plans = true) {a b : Nat} (hb : b ∈ plans.flatMap (claimsFrom · a)) :
    ∃ f g c, check (L ++ [a,b]) f g c = true := by
  obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨x,hx,y,hy,rfl,rfl,hagree⟩ := coveredFrom p _ _ hb
  rw [checkPlans_eq] at h
  have hplan := List.all_eq_true.mp h _ hp
  change (E19StarPairMaskCache.accept L p.1 &&
    p.2.all (fun w => lastFits L (E19StarPointMaps128.maps[p.1%128]!).1
      (E19StarPointMaps128.maps[p.1%128]!).2 (p.1/128) (w/16) (w%16))) = true at hplan
  obtain ⟨hbase,htail⟩ := Bool.and_eq_true_iff.mp hplan
  obtain ⟨c,hc⟩ := extendTwo (prefix_certificate L p.1 hbase)
    (List.all_eq_true.mp htail _ hx) (List.all_eq_true.mp htail _ hy) hagree
  exact ⟨_,_,c,hc⟩

private def claimsFor (plans : List Plan) (a : Nat) : List Nat :=
  plans.flatMap (claimsFrom · a)

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def checkLast (base initial pool : List Nat) (a : Nat)
    (claims : Nat) (rejections : List Nat) : Bool :=
  zipAll (fun b r => claims.testBit b ||
    if r = 0 then !E19StarDegreeMask.check (base ++ (initial ++ [a,b]))
    else if Nat.ble 4096 r then
      E19StarPairMaskCache.accept (base ++ (initial ++ [a,b])) (r-4096)
    else E19StarFastMaskMap.skip (initial ++ [a,b]) (r-1)) pool rejections

private def accept (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPlans (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (next pool a) a (masks (claimsFor plans a)) rejects)
      pool steps

private theorem last_of_grow (base initial pool : List Nat) (plans : List Plan)
    (a : Nat) (r : List Nat) (hp : checkPlans (base ++ initial) plans = true)
    (h : checkLast base initial pool a (masks (claimsFor plans a)) r = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 1 (initial ++ [a]) pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hG
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK ((initial ++ [a]) ++ [b]) then
    [(initial ++ [a]) ++ [b]] else []) at hr
  simp only [List.append_assoc,List.singleton_append] at hr
  by_cases ht : prefixOK (initial ++ [a,b]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst G
    unfold checkLast at h
    obtain ⟨code,hcode⟩ := zipAll_exists _ _ _ h hb
    rcases Bool.or_eq_true_iff.mp hcode with hclaim | hskip
    · simpa only [List.append_assoc] using soundClaim (base ++ initial) plans hp
        ((masks_mem _ _).mp hclaim)
    · by_cases hz : code = 0
      · rw [if_pos hz,← E19StarDegreeMask.inside_eq,ha] at hskip
        contradiction
      · rw [if_neg hz] at hskip
        by_cases hf : Nat.ble 4096 code = true
        · rw [if_pos hf] at hskip
          exact ⟨_,_,_,E19StarOutsideLastPlans.prefix_certificate _ _ hskip⟩
        · rw [if_neg hf] at hskip
          exact (skip_false _ _ hskip ht).elim
  · simp [ht] at hr

theorem sound (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) (h : accept base initial pool plans steps = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 2 initial pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (2 : Nat) = 1+1 from rfl,grow] at hG
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (initial ++ [a]) then
    grow (prefixOK) 1 (initial ++ [a]) (next pool a) else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true] at hr
    unfold accept at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects => exact last_of_grow base initial (next pool a) plans a rejects hp hstep hr ha
  · simp [ht] at hr

end E19StarInsideChoiceCoverage

/- Certify a single free-point occurrence in the final triple. -/

namespace E19StarInsideChoiceCoverage

open E19StarInsideFreeLayouts (highPool)
open E19StarInsideZeroPairCoverage (highRemaining highRemaining_eq skip_false)

private def acceptOne (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPlans (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (highRemaining (initial ++ [a])) a
          (masks (claimsFor plans a)) rejects)
      pool steps

theorem soundOne (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) (h : acceptOne base initial pool plans steps = true)
    {lo G : List Nat} (hlo : lo ∈ grow prefixOK 1 initial pool)
    (hG : G ∈ grow prefixOK 1 lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hlo
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
  change lo ∈ (if prefixOK (initial ++ [a]) then [initial ++ [a]] else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst lo
    unfold acceptOne at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects =>
      rw [highRemaining_eq] at hstep
      exact last_of_grow base initial (highPool (initial ++ [a])) plans a rejects hp hstep hG ha
  · simp [ht] at hr

end E19StarInsideChoiceCoverage

/- Check certificates with one or two final triples on the free point. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarOutsideLastPlans (Plan)
open E19StarInsideChoiceCoverage (accept acceptOne sound soundOne)
open E19StarInsideZeroPairCoverage (skip_false highRemaining highRemaining_eq)

namespace E19StarInsideChoiceOneTwoTree

private inductive Tree where
  | skip : Nat → Tree
  | finish : List Plan → List (Sum Nat (List Nat)) → Tree
  | branch : List Tree → Tree

private def lowTail (two : Bool) : Nat := if two then 0 else 1

private def highTail (two : Bool) : Nat := if two then 2 else 1

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def check (base : List Nat) (two : Bool) (depth : Nat) :
    List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish plans steps =>
        if two then accept base initial (highRemaining initial) plans steps
        else acceptOne base initial pool plans steps
      | .branch _ => false)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    depth

theorem verified (base : List Nat) (two : Bool) (depth : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base two depth initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK (depth + lowTail two) initial pool)
    (hG : G ∈ grow prefixOK (highTail two) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction depth generalizing initial pool tree lo G with
  | zero =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish plans steps =>
      cases two with
      | false => exact soundOne base initial pool plans steps h hlo hG ha
      | true =>
        have he : lo = initial := List.mem_singleton.mp hlo
        subst lo
        change accept base initial (highRemaining initial) plans steps = true at h
        rw [highRemaining_eq] at h
        exact sound base initial (highPool initial) plans steps h hG ha
    | branch children => contradiction
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      rw [show k + 1 + lowTail two = k + lowTail two + 1 by omega,grow] at hlo
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK (k + lowTail two) (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · simp only [ht,if_true] at hr
        have hc : zipAll (fun b t => check base two k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideChoiceOneTwoTree

/- Check the last two free-point triples after low and high prefix choices. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarInsideZeroPairCoverage (highRemaining highRemaining_eq skip_false)
open E19StarInsideChoiceOneTwoTree (Tree)

namespace E19StarInsideChoiceMixedTree

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private theorem highPool_snoc (xs : List Nat) (a : Nat) :
    highPool (xs ++ [a]) = next (highPool xs) a := by
  unfold highPool next
  simp only [List.filter_filter,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  congr 1
  funext b
  ac_rfl

private theorem split_last_two (high : Nat) (xs : List Nat) {G : List Nat}
    (h : G ∈ grow prefixOK (high+2) xs (highPool xs)) :
    ∃ mid ∈ grow prefixOK high xs (highPool xs),
      G ∈ grow prefixOK 2 mid (highPool mid) := by
  induction high generalizing xs with
  | zero => exact ⟨xs,List.mem_singleton.mpr rfl,h⟩
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,grow] at h
    obtain ⟨m,hm,ht⟩ := List.mem_flatMap.mp h
    change G ∈ (if prefixOK (xs ++ [m]) then
      grow prefixOK (n+2) (xs ++ [m]) (next (highPool xs) m) else []) at ht
    by_cases hp : prefixOK (xs ++ [m]) = true
    · rw [if_pos hp,← highPool_snoc] at ht
      obtain ⟨mid,hmid,hG⟩ := ih (xs ++ [m]) ht
      refine ⟨mid,List.mem_flatMap.mpr ⟨m,hm,?_⟩,hG⟩
      change mid ∈ (if prefixOK (xs ++ [m]) then
        grow prefixOK n (xs ++ [m]) (next (highPool xs) m) else [])
      simpa only [if_pos hp,← highPool_snoc] using hmid
    · simp [hp] at ht

private def check (base : List Nat) (high low : Nat) : List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial _ tree => E19StarInsideChoiceOneTwoTree.check
      base true high initial (highRemaining initial) tree)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    low

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem verified (base : List Nat) (high low : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base high low initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK low initial pool)
    (hG : G ∈ grow prefixOK (high+2) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction low generalizing initial pool tree lo G with
  | zero =>
    have he : lo = initial := List.mem_singleton.mp hlo
    subst lo
    obtain ⟨mid,hmid,hG⟩ := split_last_two high initial hG
    change E19StarInsideChoiceOneTwoTree.check base true high initial (highRemaining initial) tree = true at h
    rw [highRemaining_eq] at h
    exact E19StarInsideChoiceOneTwoTree.verified base true high initial (highPool initial) tree h hmin
      (by simpa [E19StarInsideChoiceOneTwoTree.lowTail] using hmid) hG ha
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK k (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · rw [if_pos ht] at hr
        have hc : zipAll (fun b t => check base high k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideChoiceMixedTree

namespace E19StarInsideMixedPairPrefix

open E19StarInsideChoiceOneTwoTree (Tree)
open E19StarInsideChoiceMixedTree (check verified)

private def finishChoices (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,unpack 17 chunks)) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkChoiceTree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  check start high low xs (concreteRemaining xs) (tree Tree Tree.skip finishChoices Tree.branch)

theorem of_choice_tree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkChoiceTree low high xs tree = true) :
    Need low high xs := by
  intro hp lo hlo G hG ha
  rw [checkChoiceTree,concreteRemaining_eq] at checked
  exact Or.inr (verified _ _ _ _ _ _ checked hp hlo hG ha)


end E19StarInsideMixedPairPrefix
end

section
/- Verify inside-star layouts from fixed prefix colorings and two appended low blocks. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open Finset
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarLayoutOrder (weight)
open E19StarOutsideMaskMap (mapMask)
open E19StarOutsideLastPlans (Plan prefix_certificate)
open E19StarOutsideBitPlanMatrix (checkPlans checkPlans_sound)
open E19StarOutsideLastExtension (extendTwo lastFits)
open E19StarPairAvailabilityCert (agree check)

namespace E19StarInsideBitChoiceCoverage

open E19StarInsideZeroPairCoverage (skip_false)

private def masks : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| masks xs

private theorem masks_mem (xs : List Nat) (b : Nat) :
    (masks xs).testBit b = true ↔ b ∈ xs := by
  induction xs with
  | nil => simp [masks]
  | cons x xs ih =>
    simp only [masks,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def claimsFrom (p : Plan) (a : Nat) : List Nat :=
  let cs := (p.2.filter fun x => x / 16 == a).map (· % 16)
  if cs.isEmpty then []
  else p.2.filterMap fun y =>
    if cs.any (fun c => decide (agree (a,c) (y/16,y%16))) then some (y/16) else none

private theorem coveredFrom (p : Plan) (a b : Nat) (h : b ∈ claimsFrom p a) :
    ∃ x ∈ p.2, ∃ y ∈ p.2, x/16 = a ∧ y/16 = b ∧ agree (x/16,x%16) (y/16,y%16) := by
  unfold claimsFrom at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨y,hy,hb⟩ := List.mem_filterMap.mp h
    split at hb
    next hs =>
      obtain ⟨c,hc,hagree⟩ := List.any_eq_true.mp hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      obtain ⟨hx,hxa⟩ := List.mem_filter.mp hx
      have hxa' : x/16 = a := beq_iff_eq.mp hxa
      exact ⟨x,hx,y,hy,hxa',Option.some.inj hb,
        hxa' ▸ decide_eq_true_eq.mp hagree⟩
    next => contradiction

private theorem soundClaim (L : List Nat) (plans : List Plan)
    (h : checkPlans L plans = true) {a b : Nat} (hb : b ∈ plans.flatMap (claimsFrom · a)) :
    ∃ f g c, check (L ++ [a,b]) f g c = true := by
  obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨x,hx,y,hy,rfl,rfl,hagree⟩ := coveredFrom p _ _ hb
  have hplan := List.all_eq_true.mp (checkPlans_sound L plans h) _ hp
  change (E19StarPairMaskCache.accept L p.1 &&
    p.2.all (fun w => lastFits L (E19StarPointMaps128.maps[p.1%128]!).1
      (E19StarPointMaps128.maps[p.1%128]!).2 (p.1/128) (w/16) (w%16))) = true at hplan
  obtain ⟨hbase,htail⟩ := Bool.and_eq_true_iff.mp hplan
  obtain ⟨c,hc⟩ := extendTwo (prefix_certificate L p.1 hbase)
    (List.all_eq_true.mp htail _ hx) (List.all_eq_true.mp htail _ hy) hagree
  exact ⟨_,_,c,hc⟩

private def claimsFor (plans : List Plan) (a : Nat) : List Nat :=
  plans.flatMap (claimsFrom · a)

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def checkLast (base initial pool : List Nat) (a : Nat)
    (claims : Nat) (rejections : List Nat) : Bool :=
  zipAll (fun b r => claims.testBit b ||
    if r = 0 then !E19StarDegreeMask.check (base ++ (initial ++ [a,b]))
    else if Nat.ble 4096 r then
      E19StarPairMaskCache.accept (base ++ (initial ++ [a,b])) (r-4096)
    else E19StarFastMaskMap.skip (initial ++ [a,b]) (r-1)) pool rejections

private def accept (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPlans (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (next pool a) a (masks (claimsFor plans a)) rejects)
      pool steps

private theorem last_of_grow (base initial pool : List Nat) (plans : List Plan)
    (a : Nat) (r : List Nat) (hp : checkPlans (base ++ initial) plans = true)
    (h : checkLast base initial pool a (masks (claimsFor plans a)) r = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 1 (initial ++ [a]) pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hG
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK ((initial ++ [a]) ++ [b]) then
    [(initial ++ [a]) ++ [b]] else []) at hr
  simp only [List.append_assoc,List.singleton_append] at hr
  by_cases ht : prefixOK (initial ++ [a,b]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst G
    unfold checkLast at h
    obtain ⟨code,hcode⟩ := zipAll_exists _ _ _ h hb
    rcases Bool.or_eq_true_iff.mp hcode with hclaim | hskip
    · simpa only [List.append_assoc] using soundClaim (base ++ initial) plans hp
        ((masks_mem _ _).mp hclaim)
    · by_cases hz : code = 0
      · rw [if_pos hz,← E19StarDegreeMask.inside_eq,ha] at hskip
        contradiction
      · rw [if_neg hz] at hskip
        by_cases hf : Nat.ble 4096 code = true
        · rw [if_pos hf] at hskip
          exact ⟨_,_,_,E19StarOutsideLastPlans.prefix_certificate _ _ hskip⟩
        · rw [if_neg hf] at hskip
          exact (skip_false _ _ hskip ht).elim
  · simp [ht] at hr

theorem sound (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) (h : accept base initial pool plans steps = true)
    {G : List Nat} (hG : G ∈ grow (prefixOK) 2 initial pool)
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (2 : Nat) = 1+1 from rfl,grow] at hG
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hG
  change G ∈ (if prefixOK (initial ++ [a]) then
    grow (prefixOK) 1 (initial ++ [a]) (next pool a) else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true] at hr
    unfold accept at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects => exact last_of_grow base initial (next pool a) plans a rejects hp hstep hr ha
  · simp [ht] at hr

end E19StarInsideBitChoiceCoverage

/- Certify a single free-point occurrence in the final triple. -/

namespace E19StarInsideBitChoiceCoverage

open E19StarInsideFreeLayouts (highPool)
open E19StarInsideZeroPairCoverage (highRemaining highRemaining_eq skip_false)

private def acceptOne (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) : Bool :=
  checkPlans (base ++ initial) plans &&
    zipAll (fun a step =>
      match step with
      | .inl r => E19StarFastMaskMap.skip (initial ++ [a]) r
      | .inr rejects => checkLast base initial (highRemaining (initial ++ [a])) a
          (masks (claimsFor plans a)) rejects)
      pool steps

theorem soundOne (base initial pool : List Nat) (plans : List Plan)
    (steps : List (Sum Nat (List Nat))) (h : acceptOne base initial pool plans steps = true)
    {lo G : List Nat} (hlo : lo ∈ grow prefixOK 1 initial pool)
    (hG : G ∈ grow prefixOK 1 lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  rw [show (1 : Nat) = 0+1 from rfl,grow] at hlo
  obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
  change lo ∈ (if prefixOK (initial ++ [a]) then [initial ++ [a]] else []) at hr
  by_cases ht : prefixOK (initial ++ [a]) = true
  · simp only [ht,if_true,List.mem_singleton] at hr
    subst lo
    unfold acceptOne at h
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨step,hstep⟩ := zipAll_exists _ _ _ hs hb
    cases step with
    | inl r => exact (skip_false _ _ hstep ht).elim
    | inr rejects =>
      rw [highRemaining_eq] at hstep
      exact last_of_grow base initial (highPool (initial ++ [a])) plans a rejects hp hstep hG ha
  · simp [ht] at hr

end E19StarInsideBitChoiceCoverage

/- Check certificates with one or two final triples on the free point. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarOutsideLastPlans (Plan)
open E19StarInsideBitChoiceCoverage (accept acceptOne sound soundOne)
open E19StarInsideZeroPairCoverage (skip_false highRemaining highRemaining_eq)

namespace E19StarInsideBitChoiceOneTwoTree

private inductive Tree where
  | skip : Nat → Tree
  | finish : List Plan → List (Sum Nat (List Nat)) → Tree
  | branch : List Tree → Tree

private def lowTail (two : Bool) : Nat := if two then 0 else 1

private def highTail (two : Bool) : Nat := if two then 2 else 1

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private def check (base : List Nat) (two : Bool) (depth : Nat) :
    List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish plans steps =>
        if two then accept base initial (highRemaining initial) plans steps
        else acceptOne base initial pool plans steps
      | .branch _ => false)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    depth

theorem verified (base : List Nat) (two : Bool) (depth : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base two depth initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK (depth + lowTail two) initial pool)
    (hG : G ∈ grow prefixOK (highTail two) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction depth generalizing initial pool tree lo G with
  | zero =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish plans steps =>
      cases two with
      | false => exact soundOne base initial pool plans steps h hlo hG ha
      | true =>
        have he : lo = initial := List.mem_singleton.mp hlo
        subst lo
        change accept base initial (highRemaining initial) plans steps = true at h
        rw [highRemaining_eq] at h
        exact sound base initial (highPool initial) plans steps h hG ha
    | branch children => contradiction
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      rw [show k + 1 + lowTail two = k + lowTail two + 1 by omega,grow] at hlo
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK (k + lowTail two) (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · simp only [ht,if_true] at hr
        have hc : zipAll (fun b t => check base two k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideBitChoiceOneTwoTree

/- Check the last two free-point triples after low and high prefix choices. -/

open E19H3Case5BitPartition (compatible)
open E19H3SmallTables (zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsidePrefixSearch (grow)
open E19StarInsideEnumeration (admissible)
open E19StarInsidePrefixSearch (prefixOK)
open E19StarInsideFreeLayouts (highPool)
open E19StarInsideZeroPairCoverage (highRemaining highRemaining_eq skip_false)
open E19StarInsideBitChoiceOneTwoTree (Tree)

namespace E19StarInsideBitChoiceMixedTree

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private theorem highPool_snoc (xs : List Nat) (a : Nat) :
    highPool (xs ++ [a]) = next (highPool xs) a := by
  unfold highPool next
  simp only [List.filter_filter,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  congr 1
  funext b
  ac_rfl

private theorem split_last_two (high : Nat) (xs : List Nat) {G : List Nat}
    (h : G ∈ grow prefixOK (high+2) xs (highPool xs)) :
    ∃ mid ∈ grow prefixOK high xs (highPool xs),
      G ∈ grow prefixOK 2 mid (highPool mid) := by
  induction high generalizing xs with
  | zero => exact ⟨xs,List.mem_singleton.mpr rfl,h⟩
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,grow] at h
    obtain ⟨m,hm,ht⟩ := List.mem_flatMap.mp h
    change G ∈ (if prefixOK (xs ++ [m]) then
      grow prefixOK (n+2) (xs ++ [m]) (next (highPool xs) m) else []) at ht
    by_cases hp : prefixOK (xs ++ [m]) = true
    · rw [if_pos hp,← highPool_snoc] at ht
      obtain ⟨mid,hmid,hG⟩ := ih (xs ++ [m]) ht
      refine ⟨mid,List.mem_flatMap.mpr ⟨m,hm,?_⟩,hG⟩
      change mid ∈ (if prefixOK (xs ++ [m]) then
        grow prefixOK n (xs ++ [m]) (next (highPool xs) m) else [])
      simpa only [if_pos hp,← highPool_snoc] using hmid
    · simp [hp] at ht

private def check (base : List Nat) (high low : Nat) : List Nat → List Nat → Tree → Bool :=
  Nat.rec
    (fun initial _ tree => E19StarInsideBitChoiceOneTwoTree.check
      base true high initial (highRemaining initial) tree)
    (fun _ recurse initial pool t =>
      match t with
      | .skip r => E19StarFastMaskMap.skip initial r
      | .finish _ _ => false
      | .branch children =>
        zipAll (fun a child => recurse (initial ++ [a]) (next pool a) child) pool children)
    low

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem verified (base : List Nat) (high low : Nat) (initial pool : List Nat)
    (tree : Tree) (h : check base high low initial pool tree = true)
    (hmin : prefixOK initial = true) {lo G : List Nat}
    (hlo : lo ∈ grow prefixOK low initial pool)
    (hG : G ∈ grow prefixOK (high+2) lo (highPool lo))
    (ha : admissible (base ++ G) = true) :
    ∃ f g c, E19StarPairAvailabilityCert.check (base ++ G) f g c = true := by
  induction low generalizing initial pool tree lo G with
  | zero =>
    have he : lo = initial := List.mem_singleton.mp hlo
    subst lo
    obtain ⟨mid,hmid,hG⟩ := split_last_two high initial hG
    change E19StarInsideBitChoiceOneTwoTree.check base true high initial (highRemaining initial) tree = true at h
    rw [highRemaining_eq] at h
    exact E19StarInsideBitChoiceOneTwoTree.verified base true high initial (highPool initial) tree h hmin
      (by simpa [E19StarInsideBitChoiceOneTwoTree.lowTail] using hmid) hG ha
  | succ k ih =>
    cases tree with
    | skip r => exact (skip_false _ _ h hmin).elim
    | finish _ _ => contradiction
    | branch children =>
      obtain ⟨a,hb,hr⟩ := List.mem_flatMap.mp hlo
      change lo ∈ (if prefixOK (initial ++ [a]) then
        grow prefixOK k (initial ++ [a]) (next pool a) else []) at hr
      by_cases ht : prefixOK (initial ++ [a]) = true
      · rw [if_pos ht] at hr
        have hc : zipAll (fun b t => check base high k (initial ++ [b]) (next pool b) t)
            pool children = true := h
        obtain ⟨t,hchecked⟩ := zipAll_exists _ _ _ hc hb
        exact ih _ _ _ hchecked ht hr hG ha
      · simp [ht] at hr

end E19StarInsideBitChoiceMixedTree

namespace E19StarInsideMixedPairPrefix

open E19StarInsideBitChoiceOneTwoTree (Tree)
open E19StarInsideBitChoiceMixedTree (check verified)

private def finishBitChoices (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,unpack 17 chunks)) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkBitChoiceTree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  check start high low xs (concreteRemaining xs) (tree Tree Tree.skip finishBitChoices Tree.branch)

theorem of_bit_choice_tree (low high : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkBitChoiceTree low high xs tree = true) :
    Need low high xs := by
  intro hp lo hlo G hG ha
  rw [checkBitChoiceTree,concreteRemaining_eq] at checked
  exact Or.inr (verified _ _ _ _ _ _ checked hp hlo hG ha)


end E19StarInsideMixedPairPrefix
namespace E19StarInsideOneTwoPrefix

open E19StarInsideBitChoiceOneTwoTree (Tree)

private def finishBitChoices (plans : List (Nat × List (Nat × Nat)))
    (steps : List (Nat × List (Nat × Nat))) : Tree :=
  .finish (plans.map fun (code,chunks) => (code,unpack 17 chunks)) (steps.map fun (r,chunks) =>
      if r = 0 then .inr (unpack 12 chunks) else .inl (r-1))

private def checkBitChoiceTree (two : Bool) (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α) : Bool :=
  E19StarInsideBitChoiceOneTwoTree.check start two depth xs (concreteRemaining xs) (tree Tree Tree.skip finishBitChoices Tree.branch)

theorem of_bit_choice_tree (two : Bool) (depth : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : checkBitChoiceTree two depth xs tree = true) :
    Need two depth xs := by
  intro hp lo hlo G hG ha
  rw [checkBitChoiceTree,concreteRemaining_eq] at checked
  exact Or.inr (E19StarInsideBitChoiceOneTwoTree.verified _ _ _ _ _ _ checked hp hlo hG ha)

end E19StarInsideOneTwoPrefix

end

end E19StarZeroBridge13

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem mixed_need_spec : ∃ P : Nat → Prop, ∀ d, P d = Need (fun n => n = d) :=
  ⟨fun d => Need (fun n => n = d), fun _ => rfl⟩

theorem mixed_path_spec :
    ∃ C : Nat → Nat → List Nat → Prop, ∀ lo hi xs, C lo hi xs = E19StarZeroBridge13.E19StarInsideMixedPairPrefix.Need lo hi xs :=
  ⟨E19StarZeroBridge13.E19StarInsideMixedPairPrefix.Need, fun _ _ _ => rfl⟩


theorem mixed_path_of_bounded (lo hi k : Nat) (xs : List Nat) (p : Nat)
    (hk : k + lo + hi + 2 ≤ 13)
    (h : E19StarZeroBridge13.E19StarInsideMixedPairPrefix.boundedCheck k xs p = true) :
    Classical.choose mixed_path_spec lo hi xs :=
  (Classical.choose_spec mixed_path_spec lo hi xs).mpr
    (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_bounded lo hi k xs p hk h)


theorem mixed_path_bounded_rows (lo hi k : Nat) (xs : List Nat) (table : List (Nat × Nat))
    (hk : k + lo + hi + 2 ≤ 13)
    (checked : (table.all fun (m,p) =>
      E19StarZeroBridge13.E19StarInsideMixedPairPrefix.boundedCheck k (xs ++ [m]) p) = true) :
    ∀ row ∈ table, Classical.choose mixed_path_spec lo hi (xs ++ [row.1]) := by
  rintro ⟨m,p⟩ hm
  exact mixed_path_of_bounded lo hi k (xs ++ [m]) p hk (List.all_eq_true.mp checked _ hm)


theorem mixed_path_of_tree (lo hi : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideMixedPairPrefix.checkTree lo hi xs tree = true) :
    Classical.choose mixed_path_spec lo hi xs :=
  (Classical.choose_spec mixed_path_spec lo hi xs).mpr (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_tree lo hi xs tree checked)

theorem mixed_path_of_choice_tree (lo hi : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideMixedPairPrefix.checkChoiceTree lo hi xs tree = true) :
    Classical.choose mixed_path_spec lo hi xs :=
  (Classical.choose_spec mixed_path_spec lo hi xs).mpr (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_choice_tree lo hi xs tree checked)

theorem mixed_path_of_bit_choice_tree (lo hi : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideMixedPairPrefix.checkBitChoiceTree lo hi xs tree = true) :
    Classical.choose mixed_path_spec lo hi xs :=
  (Classical.choose_spec mixed_path_spec lo hi xs).mpr (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_bit_choice_tree lo hi xs tree checked)

theorem one_path_of_bit_choice_tree (d : Nat) (xs : List Nat)
    (tree : (α : Type) → (Nat → α) →
      (List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α) →
      (List α → α) → α)
    (checked : E19StarZeroBridge13.E19StarInsideOneTwoPrefix.checkBitChoiceTree false d xs tree = true) :
    Classical.choose one_path_spec d xs :=
  (Classical.choose_spec one_path_spec d xs).mpr (E19StarZeroBridge13.E19StarInsideOneTwoPrefix.of_bit_choice_tree false d xs tree checked)

theorem mixed_path_of_low_children (lo hi : Nat) (xs chosen steps : List Nat)
    (checked : E19StarZeroBridge13.E19H3SmallTables.zipAll (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.childCheck xs chosen) (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.concreteRemaining xs) steps = true)
    (children : ∀ m ∈ chosen, Classical.choose mixed_path_spec lo hi (xs ++ [m])) :
    Classical.choose mixed_path_spec (lo+1) hi xs :=
  (Classical.choose_spec mixed_path_spec (lo+1) hi xs).mpr
    (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_low_children lo hi xs chosen steps checked
      (fun m hm => (Classical.choose_spec mixed_path_spec lo hi (xs ++ [m])).mp (children m hm)))

theorem mixed_path_of_high_children (hi : Nat) (xs chosen steps : List Nat)
    (checked : E19StarZeroBridge13.E19H3SmallTables.zipAll (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.childCheck xs chosen) (E19StarZeroBridge13.E19StarInsideZeroPairCoverage.highRemaining xs) steps = true)
    (children : ∀ m ∈ chosen, Classical.choose mixed_path_spec 0 hi (xs ++ [m])) :
    Classical.choose mixed_path_spec 0 (hi+1) xs :=
  (Classical.choose_spec mixed_path_spec 0 (hi+1) xs).mpr
    (E19StarZeroBridge13.E19StarInsideMixedPairPrefix.of_high_children hi xs chosen steps checked
      (fun m hm => (Classical.choose_spec mixed_path_spec 0 hi (xs ++ [m])).mp (children m hm)))

theorem split_mixed (h3 : Classical.choose mixed_need_spec 3)
    (h4 : Classical.choose mixed_need_spec 4) (h5 : Classical.choose mixed_need_spec 5) : H4 := by
  intro G hg hd
  have ha := (List.mem_filter.mp hg).2
  have hdle : freeDegree G ≤ 5 :=
    Nat.ble_eq.mp (List.all_eq_true.mp ha (⟨12,by decide⟩ : Fin 13) (List.mem_finRange _))
  by_cases h : freeDegree G = 3
  · exact (Classical.choose_spec mixed_need_spec 3).mp h3 G hg h
  by_cases h' : freeDegree G = 4
  · exact (Classical.choose_spec mixed_need_spec 4).mp h4 G hg h'
  · exact (Classical.choose_spec mixed_need_spec 5).mp h5 G hg (by omega)

set_option maxRecDepth 18000 in
theorem close_three (h : Classical.choose mixed_path_spec 5 1 []) :
    Classical.choose mixed_need_spec 3 := by
  apply (Classical.choose_spec mixed_need_spec 3).mpr
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideMixedPairPrefix.cover 5 1
    ((Classical.choose_spec mixed_path_spec 5 1 []).mp h) G hg hd

set_option maxRecDepth 18000 in
theorem close_four (h : Classical.choose mixed_path_spec 4 2 []) :
    Classical.choose mixed_need_spec 4 := by
  apply (Classical.choose_spec mixed_need_spec 4).mpr
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideMixedPairPrefix.cover 4 2
    ((Classical.choose_spec mixed_path_spec 4 2 []).mp h) G hg hd

set_option maxRecDepth 18000 in
theorem close_five (h : Classical.choose mixed_path_spec 3 3 []) :
    Classical.choose mixed_need_spec 5 := by
  apply (Classical.choose_spec mixed_need_spec 5).mpr
  intro G hg hd
  exact E19StarZeroBridge13.E19StarInsideMixedPairPrefix.cover 3 3
    ((Classical.choose_spec mixed_path_spec 3 3 []).mp h) G hg hd

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace PrunedSearch
export E19StarInsidePrefixSearch (pruned)
export E19StarInsideEnumeration (admissible)
export E19StarLayoutOrder (weight)
export E19H3Case5BitPartition (encodePoints)
export E19StarOutsideMaskMap (mapMask)
export E19StarInsidePermutations (codes)
export E19StarInsidePrefixSearch (prefixOK)
export E19StarOutsidePrefixSearch (grow)
export E19StarInsideEnumeration (start)
export E19StarInsideEnumeration (pool)
export E19StarCompletionFast (neighbors)
end PrunedSearch

/- The high-mask-first checker uses the same abstract enumeration depth. -/




theorem insideWeight_step (a : Nat) (xs : List Nat) :
    PrunedSearch.weight (a :: xs) = a * 8192^xs.length + PrunedSearch.weight xs := rfl


theorem insideEncode_step (i : Fin 13) (xs : List (Fin 13)) :
    PrunedSearch.encodePoints (i :: xs) = (2^i.val) ||| PrunedSearch.encodePoints xs := rfl


theorem insideMap_apply (code mask : Nat) :
    PrunedSearch.mapMask code mask = PrunedSearch.encodePoints (((List.finRange 13).filter fun i =>
      mask.testBit i.val).map fun i => Fin.ofNat (n := 13) ((code >>> (4*i.val)) % 16)) := rfl



theorem insidePrefix_apply (xs : List Nat) :
    PrunedSearch.prefixOK xs = PrunedSearch.codes.all (fun c =>
      Nat.ble (PrunedSearch.weight xs) (PrunedSearch.weight ((xs.map (PrunedSearch.mapMask c)).toFinset.sort (· ≤ ·)))) :=
  rfl


theorem insideGrow_zero (test : List Nat → Bool) (xs pool : List Nat) :
    PrunedSearch.grow test 0 xs pool = [xs] := rfl

theorem insideGrow_next (test : List Nat → Bool) (n : Nat) (xs pool : List Nat) :
    PrunedSearch.grow test (n+1) xs pool = pool.flatMap (fun a =>
      if test (xs ++ [a]) then PrunedSearch.grow test n (xs ++ [a])
        (pool.filter fun b => Nat.blt a b && E19H3Case5BitPartition.compatible a b)
      else []) := rfl



theorem insidePruned_apply (n : Nat) :
    PrunedSearch.pruned n = (PrunedSearch.grow PrunedSearch.prefixOK n [] PrunedSearch.pool).map (PrunedSearch.start ++ ·) := rfl


theorem insideNeighbors_step (i a : Nat) (xs : List Nat) :
    PrunedSearch.neighbors i (a :: xs) =
      if a.testBit i then a ||| PrunedSearch.neighbors i xs else PrunedSearch.neighbors i xs := rfl

open E19StarPairAvailabilityCert (permOK rows agree partner) in
theorem insideCertificate_apply (L : List Nat) (f g c : Nat) :
    E19StarPairAvailabilityCert.check L f g c =
      (permOK f g && decide ((rows L c).Pairwise agree) &&
        (rows L c).all (fun R => Nat.blt R.2 13 && (List.range 13).all fun i =>
          !R.1.testBit i || (partner f g R.2 i == i) ||
            (PrunedSearch.neighbors i L).testBit (partner f g R.2 i))) := rfl

theorem of_inside_pair_certificates (d : Nat)
    (covered : ∀ G ∈ PrunedSearch.pruned 8, PrunedSearch.admissible G = true →
      G.countP (fun m => m.testBit 12) = d →
      ∃ f g c, E19StarPairAvailabilityCert.check G f g c = true) :
    Classical.choose mixed_need_spec d := by
  apply (Classical.choose_spec mixed_need_spec d).mpr
  intro G hG hdegree
  obtain ⟨hm,hvalid⟩ := List.mem_filter.mp hG
  exact Or.inr (covered G hm hvalid hdegree)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace E19InsideShared
export E19H3Case5BitPartition (compatible encodeBlock encodePoints blockPoints compatible_of_linear)
export E19StarZeroBridge13.E19H3SmallTables (zipAll)
export E19StarZeroBridge13.E19H3SmallCases (zipAll_exists)
export E19StarCanonBase (decode decode_encode)
export E19StarCompletionFast (neighbors)
export E19StarZeroBridge13.E19StarGrowSound (selections)
export E19StarInsideCanon (base petals)
export E19StarInsideEnumeration (start pool pool_eq start_eq start_geometry eligible admissible mask_geometry)
export E19StarInsidePermutations (codes equivalence preserves preserves_refl preserves_trans)
export E19StarInsidePrefixSearch (pruned)
export E19StarLayoutOrder (weight)
export E19StarNormalize (Block)
export E19StarZeroBridge13.E19StarOutsideLastExtension (extendTwo lastFits)
export E19StarZeroBridge13.E19StarOutsideLastMatrix (checkPlans checkPlans_eq)
export E19StarZeroBridge13.E19StarOutsideLastPlans (Plan checkPlan prefix_certificate)
export E19StarOutsideMaskMap (mapMask mapMask_eq)
export E19StarOutsidePermutations (label)
export E19StarPairAvailability (large)
export E19StarPairAvailabilityCert (rows agree available check digit permOK partner)
export E19TwelveLayoutKey (mask_bound)
end E19InsideShared
