import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Split the degree-five star using a certified partial matching. -/

/- Support and disjointness counts for a degree-five star. -/

open Finset
open scoped Classical

namespace E19StarGeometry

theorem centerPairs (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) (hv : ∃ A ∈ L, 3 ≤ A.card ∧ v ∈ A) :
    let S := L.filter fun A => 3 ≤ A.card ∧ v ∈ A
    L.filter (fun e => e.card = 2 ∧ v ∈ e) =
      (univ \ S.biUnion id).image (fun w => ({v,w} : Finset (Fin 13))) := by
  intro S
  have hvS : v ∈ S.biUnion id := by
    obtain ⟨A,hA,hA3,hvA⟩ := hv
    exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hA3,hvA⟩,hvA⟩
  ext e
  constructor
  · intro he
    obtain ⟨heL,he2,hve⟩ := mem_filter.mp he
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he2
    simp only [mem_insert,mem_singleton] at hve
    rcases hve with rfl | rfl
    · refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      obtain ⟨hAL,hA3,hvA⟩ := mem_filter.mp hA
      have hne : ({v,y} : Finset (Fin 13)) ≠ A := by
        intro he
        rw [← he,card_pair hxy] at hA3
        omega
      have hh := hlin _ heL A hAL hne
      rw [inter_eq_left.mpr (insert_subset hvA (singleton_subset_iff.mpr hyA)),
        card_pair hxy] at hh
      omega
    · refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,?_⟩,pair_comm _ _⟩
      intro hx
      obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
      obtain ⟨hAL,hA3,hvA⟩ := mem_filter.mp hA
      have hne : ({x,v} : Finset (Fin 13)) ≠ A := by
        intro he
        rw [← he,card_pair hxy] at hA3
        omega
      have hh := hlin _ heL A hAL hne
      rw [inter_eq_left.mpr (insert_subset (show x ∈ A from hxA) (singleton_subset_iff.mpr hvA)),
        card_pair hxy] at hh
      omega
  · intro he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    have hw' := (mem_sdiff.mp hw).2
    have hne : v ≠ w := fun he => hw' (he ▸ hvS)
    obtain ⟨A,hA,hvA,hwA⟩ := hcov v w hne
    have hA2 : A.card = 2 := by
      have hlo := hsize A hA
      by_contra hbad
      exact hw' (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,by omega,hvA⟩,hwA⟩)
    have heq : ({v,w} : Finset (Fin 13)) = A :=
      eq_of_subset_of_card_le (insert_subset hvA (singleton_subset_iff.mpr hwA))
        (by rw [card_pair hne,hA2])
    rw [heq]
    exact mem_filter.mpr ⟨hA,hA2,hvA⟩

set_option maxHeartbeats 1000000 in
theorem disjoint_count (L S : Finset (Finset (Fin 13))) (hSL : S ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (hv : ∀ A ∈ S, v ∈ A)
    (r : Finset (Fin 13)) (hr : r ∈ L) (hrv : v ∉ r) :
    (S.filter fun A => Disjoint r A).card = S.card - (r ∩ S.biUnion id).card := by
  let I := S.filter fun A => (r ∩ A).Nonempty
  have hpart : (S.filter fun A => Disjoint r A).card + I.card = S.card := by
    have h := card_filter_add_card_filter_not (s := S) (p := fun A => Disjoint r A)
    simpa only [I, disjoint_iff_inter_eq_empty, ne_eq, nonempty_iff_ne_empty] using h
  have hcap (A : Finset (Fin 13)) (hA : A ∈ S) : (r ∩ A).card ≤ 1 := by
    exact hlin r hr A (hSL hA) (fun he => hrv (he.symm ▸ hv A hA))
  have hI : r ∩ S.biUnion id = I.biUnion (fun A => r ∩ A) := by
    ext w
    simp only [mem_inter,mem_biUnion,mem_filter,id_eq,I]
    constructor
    · rintro ⟨hwr,A,hAS,hwA⟩
      exact ⟨A,⟨hAS,w,mem_inter.mpr ⟨hwr,hwA⟩⟩,hwr,hwA⟩
    · rintro ⟨A,⟨hAS,_⟩,hwr,hwA⟩
      exact ⟨hwr,A,hAS,hwA⟩
  have hd : (I : Set (Finset (Fin 13))).PairwiseDisjoint (fun A => r ∩ A) := by
    intro A hA B hB hne
    refine disjoint_left.mpr fun w hwA hwB => ?_
    obtain ⟨hwr,hwA⟩ := mem_inter.mp hwA
    obtain ⟨_,hwB⟩ := mem_inter.mp hwB
    have hAS := (mem_filter.mp hA).1
    have hBS := (mem_filter.mp hB).1
    have hs : ({v,w} : Finset (Fin 13)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨hv A hAS,hv B hBS⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwA,hwB⟩))
    have hh := (card_le_card hs).trans (hlin A (hSL hAS) B (hSL hBS) hne)
    have hne : v ≠ w := fun he => hrv (he.symm ▸ hwr)
    rw [card_pair hne] at hh
    omega
  have hc : (r ∩ S.biUnion id).card = I.card := by
    rw [hI,card_biUnion hd]
    trans ∑ _A ∈ I, 1
    · apply sum_congr rfl
      intro A hA
      apply le_antisymm (hcap A (mem_filter.mp hA).1)
      exact card_pos.mpr (mem_filter.mp hA).2
    · rw [sum_const,smul_eq_mul,mul_one]
  omega

set_option maxHeartbeats 1000000 in
theorem meeting_two_petals (L R : Finset (Finset (Fin 13))) (hRL : R ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (A B : Finset (Fin 13)) (hAL : A ∈ L) (hBL : B ∈ L) (hAB : A ≠ B)
    (hA3 : A.card = 3) (hB3 : B.card = 3) (hvA : v ∈ A) (hvB : v ∈ B)
    (hR : ∀ r ∈ R, v ∉ r ∧ (r ∩ A).Nonempty ∧ (r ∩ B).Nonempty) : R.card ≤ 4 := by
  let X := A.erase v
  let Y := B.erase v
  have hd : Disjoint X Y := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hxv,hxA⟩ := mem_erase.mp hx
    obtain ⟨_,hxB⟩ := mem_erase.mp hy
    have hpair : ({v,x} : Finset (Fin 13)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨hvA,hvB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxA,hxB⟩))
    have hc := (card_le_card hpair).trans (hlin A hAL B hBL hAB)
    rw [card_pair hxv.symm] at hc
    omega
  have hpoint (r : ↑R) : ∃ x ∈ X, ∃ y ∈ Y, x ∈ r.1 ∧ y ∈ r.1 := by
    obtain ⟨hrv,⟨x,hx⟩,⟨y,hy⟩⟩ := hR r.1 r.2
    obtain ⟨hxr,hxA⟩ := mem_inter.mp hx
    obtain ⟨hyr,hyB⟩ := mem_inter.mp hy
    refine ⟨x,mem_erase.mpr ⟨fun h => hrv (h ▸ hxr),hxA⟩,
      y,mem_erase.mpr ⟨fun h => hrv (h ▸ hyr),hyB⟩,hxr,hyr⟩
  choose x hx y hy hxy using hpoint
  let f (r : ↑R) : ↑X × ↑Y := (⟨x r,hx r⟩,⟨y r,hy r⟩)
  have hfi : Function.Injective f := by
    intro r s he
    by_contra hne
    have hrs : r.1 ≠ s.1 := fun h => hne (Subtype.ext h)
    have hxrs : x r = x s := congrArg (fun z : ↑X × ↑Y => z.1.1) he
    have hyrs : y r = y s := congrArg (fun z : ↑X × ↑Y => z.2.1) he
    have hneXY : x r ≠ y r := fun h => disjoint_left.mp hd (hx r) (h.symm ▸ hy r)
    have hsub : ({x r,y r} : Finset (Fin 13)) ⊆ r.1 ∩ s.1 :=
      insert_subset (mem_inter.mpr ⟨(hxy r).1,hxrs.symm ▸ (hxy s).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hxy r).2,hyrs.symm ▸ (hxy s).2⟩))
    have hle := (card_le_card hsub).trans (hlin r.1 (hRL r.2) s.1 (hRL s.2) hrs)
    rw [card_pair hneXY] at hle
    omega
  have hh := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    show X.card = 2 by rw [show X = A.erase v from rfl,card_erase_of_mem hvA,hA3],
    show Y.card = 2 by rw [show Y = B.erase v from rfl,card_erase_of_mem hvB,hB3]] at hh
  exact hh

set_option maxHeartbeats 1500000 in
theorem partial_star_matching (L R S : Finset (Finset (Fin 13)))
    (hRL : R ⊆ L) (hSL : S ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13)
    (hR : ∀ A ∈ R, A.card = 3 ∧ v ∉ A)
    (hS : ∀ A ∈ S, A.card = 3 ∧ v ∈ A)
    (k : ℕ) (hk : k ≤ R.card) (hkS : k+1 ≤ S.card)
    (hbound : 4 ≤ (S.card-3) + (R.card-k)) :
    ∃ f : ↑R → Sum ↑S (Fin (R.card-k)),
      Function.Injective f ∧
      (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧
      k ≤ (univ.filter fun A : ↑R => ∃ B : ↑S, f A = Sum.inl B).card := by
  let N (A : ↑R) := univ.filter fun B : ↑S => Disjoint A.1 B.1
  let D : Finset (Sum ↑S (Fin (R.card-k))) := univ.image Sum.inr
  let P (A : ↑R) := (N A).image Sum.inl ∪ D
  have hD : D.card = R.card-k := by
    rw [show D = _ from rfl, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hN (A : ↑R) : S.card - 3 ≤ (N A).card := by
    let W := S.filter fun B => Disjoint A.1 B
    have he : (N A).image Subtype.val = W := by
      ext B
      simp only [N, W, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨B,hBS,hBd,rfl⟩
        exact ⟨hBS,hBd⟩
      · rintro ⟨hBS,hBd⟩
        exact ⟨B,hBS,hBd,rfl⟩
    rw [← card_image_of_injective (N A) Subtype.val_injective, he,
      disjoint_count L S hSL hlin v (fun X hX => (hS X hX).2) A.1 (hRL A.2) (hR A.1 A.2).2]
    exact Nat.sub_le_sub_left ((card_le_card inter_subset_left).trans_eq (hR A.1 A.2).1) _
  have hHall (U : Finset ↑R) : U.card ≤ (U.biUnion P).card := by
    by_cases hU : U.Nonempty
    · obtain ⟨A,hA⟩ := hU
      let J := U.biUnion N
      have hJlower : S.card-3 ≤ J.card := (hN A).trans (card_le_card (subset_biUnion_of_mem N hA))
      have hleft : J.image Sum.inl ⊆ U.biUnion P := by
        intro x hx
        obtain ⟨B,hBJ,rfl⟩ := mem_image.mp hx
        obtain ⟨A,hAU,hB⟩ := mem_biUnion.mp hBJ
        exact mem_biUnion.mpr ⟨A,hAU,mem_union_left _ (mem_image_of_mem _ hB)⟩
      have hright : D ⊆ U.biUnion P := fun x hx =>
        mem_biUnion.mpr ⟨A,hA,mem_union_right _ hx⟩
      have hjd : Disjoint (J.image Sum.inl) D := by
        refine disjoint_left.mpr fun z hz hz' => ?_
        obtain ⟨B,_,rfl⟩ := mem_image.mp hz
        obtain ⟨i,_,he⟩ := mem_image.mp hz'
        cases he
      have hle := card_le_card (union_subset hleft hright)
      rw [card_union_of_disjoint hjd, card_image_of_injective _ Sum.inl_injective,hD] at hle
      apply Nat.le_trans _ hle
      by_cases hJ : k ≤ J.card
      · have hh : U.card ≤ R.card := by
          simpa only [card_univ,Fintype.card_coe] using card_le_card (subset_univ U)
        omega
      · let T : Finset ↑S := univ \ J
        have hT : 2 ≤ T.card := by
          rw [show T = univ \ J from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_coe]
          omega
        obtain ⟨AB,hABsub,hAB2⟩ := exists_subset_card_eq hT
        obtain ⟨A,B,hne,rfl⟩ := card_eq_two.mp hAB2
        have hA' : A ∈ T := hABsub (by simp)
        have hB' : B ∈ T := hABsub (by simp)
        let V := U.image Subtype.val
        have hVL : V ⊆ L := by
          intro r hr
          obtain ⟨r,_,rfl⟩ := mem_image.mp hr
          exact hRL r.2
        have hmeet (C : ↑S) (hCJ : C ∈ T) (r : Finset (Fin 13)) (hr : r ∈ V) :
            (r ∩ C.1).Nonempty := by
          obtain ⟨r,hUr,rfl⟩ := mem_image.mp hr
          have hn : C ∉ J := (mem_sdiff.mp hCJ).2
          by_contra he
          have hd : Disjoint r.1 C.1 := disjoint_iff_inter_eq_empty.mpr
            (not_nonempty_iff_eq_empty.mp he)
          exact hn (mem_biUnion.mpr ⟨r,hUr,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
        have hRV (r : Finset (Fin 13)) (hr : r ∈ V) : v ∉ r := by
          obtain ⟨r,_,rfl⟩ := mem_image.mp hr
          exact (hR r.1 r.2).2
        have hV := meeting_two_petals L V hVL hlin v A.1 B.1 (hSL A.2) (hSL B.2)
          (fun he => hne (Subtype.ext he)) (hS A.1 A.2).1 (hS B.1 B.2).1
          (hS A.1 A.2).2 (hS B.1 B.2).2
          (fun r hr => ⟨hRV r hr,hmeet A hA' r hr,hmeet B hB' r hr⟩)
        rw [show V = _ from rfl,card_image_of_injective _ Subtype.val_injective] at hV
        omega
    · simp [not_nonempty_iff_eq_empty.mp hU]
  obtain ⟨f,hfi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective P).mp hHall
  let M := univ.filter fun A : ↑R => ∃ B : ↑S, f A = Sum.inl B
  refine ⟨f,hfi,?_,?_⟩
  · intro A B h
    have hh : Sum.inl B ∈ P A := h ▸ hf A
    rcases mem_union.mp hh with hN' | hD'
    · obtain ⟨C,hC,he⟩ := mem_image.mp hN'
      have hB : B ∈ N A := (Sum.inl_injective he) ▸ hC
      exact (mem_filter.mp hB).2
    · obtain ⟨x,_,he⟩ := mem_image.mp hD'
      cases he
  · change k ≤ M.card
    let X : Finset ↑R := univ \ M
    have hx : X.image f ⊆ D := by
      intro x hx
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
      cases he : f A with
      | inl B => exact False.elim ((mem_sdiff.mp hA).2 (mem_filter.mpr ⟨mem_univ _,B,he⟩))
      | inr z =>
        exact mem_image_of_mem Sum.inr (mem_univ z)
    have hle := card_le_card hx
    rw [card_image_of_injective _ hfi,hD,show X = _ from rfl,card_sdiff,inter_univ,
      card_univ,Fintype.card_coe] at hle
    omega

set_option maxHeartbeats 1200000 in
theorem star_pairing (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ b' ∈ L, b' ≠ b → b'.card ≤ 3)
    (v : Fin 13)
    (hle : 11 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hstar : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5) :
    (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) ∧
      (v ∉ b → 12 ≤ (L.filter fun A => 3 ≤ A.card).card → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-4)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 4 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card)) := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S3 := L.filter fun A => 3 ≤ A.card ∧ v ∈ A
  let S := S3.erase b
  let R := (L3 \ S3).erase b
  have hS3 : S3 = L3.filter (fun A => v ∈ A) := by simp [L3,S3,filter_filter]
  have hSc : S3.card = 5 := hS3.trans (by rfl) ▸ hstar
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hSL3 : S3 ⊆ L3 := fun A hA => by rw [hS3] at hA; exact (mem_filter.mp hA).1
  have hRL : R ⊆ L := (erase_subset _ _).trans (sdiff_subset.trans (filter_subset _ _))
  have hSL : S ⊆ L := (erase_subset _ _).trans (hSL3.trans (filter_subset _ _))
  have hRthree (A : Finset (Fin 13)) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hne,hA'⟩ := mem_erase.mp hA
    obtain ⟨hA3,hAn⟩ := mem_sdiff.mp hA'
    refine ⟨le_antisymm (hb3 A (hRL hA) hne) (mem_filter.mp hA3).2,fun hv => ?_⟩
    exact hAn (mem_filter.mpr ⟨hRL hA,(mem_filter.mp hA3).2,hv⟩)
  have hSthree (A : Finset (Fin 13)) (hA : A ∈ S) : A.card = 3 ∧ v ∈ A := by
    obtain ⟨hne,hA'⟩ := mem_erase.mp hA
    obtain ⟨hAL,hA3,hv⟩ := mem_filter.mp hA'
    exact ⟨le_antisymm (hb3 A hAL hne) hA3,hv⟩
  have hRcard : R.card = if v ∈ b then L3.card-5 else L3.card-6 := by
    by_cases hv : v ∈ b
    · have hbS : b ∈ S3 := mem_filter.mpr ⟨hb,(mem_filter.mp hbL3).2,hv⟩
      have hnot : b ∉ L3 \ S3 := fun h => (mem_sdiff.mp h).2 hbS
      simp only [R,erase_eq_of_notMem hnot,if_pos hv,card_sdiff_of_subset hSL3,hSc]
    · have hbS : b ∉ S3 := fun h => hv (mem_filter.mp h).2.2
      have hmem := mem_sdiff.mpr ⟨hbL3,hbS⟩
      rw [show R = (L3 \ S3).erase b from rfl, card_erase_of_mem hmem,
        card_sdiff_of_subset hSL3,hSc,if_neg hv]
      omega
  have hScard : S.card = if v ∈ b then 4 else 5 := by
    by_cases hv : v ∈ b
    · have hbS : b ∈ S3 := mem_filter.mpr ⟨hb,(mem_filter.mp hbL3).2,hv⟩
      rw [show S = S3.erase b from rfl,card_erase_of_mem hbS,hSc,if_pos hv]
    · have hbS : b ∉ S3 := fun h => hv (mem_filter.mp h).2.2
      simp only [S,erase_eq_of_notMem hbS,hSc,if_neg hv]
  have hpair (k : ℕ) (hk : k ≤ R.card) (hkS : k+1 ≤ S.card)
      (hkbound : 4 ≤ (S.card-3)+(R.card-k)) : (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-k)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ k ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) :=
    partial_star_matching L R S hRL hSL hlin v hRthree hSthree k hk hkS hkbound
  change 11 ≤ L3.card at hle
  constructor
  · refine hpair 3 ?_ ?_ ?_ <;> simp only [hRcard,hScard] <;> split_ifs <;> omega
  · intro hv h12
    change 12 ≤ L3.card at h12
    refine hpair 4 ?_ ?_ ?_ <;> simp only [hRcard,hScard,if_neg hv] <;> omega

end E19StarGeometry

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∉ b → (S.biUnion id).card = 11 →
  L3.card = 11 → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∉ b → (S.biUnion id).card = 11 →
  12 ≤ L3.card → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-4)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 4 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v S hs5 hd5 hv hsW
  obtain ⟨hpair3,hpair4⟩ := E19StarGeometry.star_pairing L hlin b hb hb4 hb3 v hge hs5
  by_cases hn : L3.card = 11
  · exact h1 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn hpair3
  have hn' : 12 ≤ L3.card := by omega
  exact h2 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn' (hpair4 hv hn')

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
