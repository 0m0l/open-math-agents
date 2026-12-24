import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1
import Mathlib
-- Credit: @kumagi
/-! First-mask matching obstruction using the common missing-neighbor set of vertices 1 and 3.
The parent reduction is by @kumagi, building on @CharlesDardaman. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1
set_option maxHeartbeats 1200000 in
theorem independent_nine_shared (G : SimpleGraph (Fin 11))
    (ga : ∀ i ∈ ({0,2,4,7} : Finset (Fin 11)), ¬G.Adj 1 i ∧ ¬G.Adj 3 i)
    (C : SimpleGraph (Fin 21))
    (S : Finset (Fin 21)) (x y : Fin 21) (hS : S.card=9)
    (hI : C.IsIndepSet (S : Set (Fin 21))) (hx : x∉S) (hy : y∉S)
    (hxy : x≠y) (hN : ¬C.Adj x y)
    (hU : (S.filter (fun z=>C.Adj x z ∨ C.Adj y z)).card≤4) :
    G ⊑ Cᶜ := by
  classical
  let A : Finset (Fin 11) := {0,2,4,7}
  let B : Finset (Fin 11) := {5,6,8,9,10}
  let F := S.filter (fun z=>C.Adj x z ∨ C.Adj y z)
  have hFS : F ⊆ S := filter_subset _ _
  have hF : F.card≤4 := hU
  have hd : 4-F.card ≤ (S \ F).card := by
    rw [card_sdiff_of_subset hFS,hS]
    omega
  obtain ⟨T,hT,htc⟩ := exists_subset_card_eq hd
  let U := F ∪ T
  have hFT : Disjoint F T := by
    refine disjoint_left.mpr ?_
    intro z hz hzt
    exact (mem_sdiff.mp (hT hzt)).2 hz
  have hUc : U.card=4 := by
    rw [card_union_of_disjoint hFT,htc]
    omega
  have hUS : U ⊆ S := union_subset hFS (hT.trans sdiff_subset)
  let V := S \ U
  have hVc : V.card=5 := by rw [card_sdiff_of_subset hUS,hS,hUc]
  have hAc : A.card=4 := by decide
  have hBc : B.card=5 := by decide
  let ea : A ≃ U := Finset.equivOfCardEq (hAc.trans hUc.symm)
  let eb : B ≃ V := Finset.equivOfCardEq (hBc.trans hVc.symm)
  have partition (i : Fin 11) (i2 : i≠1) (i4 : i≠3) (inA : i∉A) : i∈B := by
    fin_cases i <;> simp_all [A,B]
  let f (i : Fin 11) : Fin 21 :=
    if i2 : i=1 then x else if i4 : i=3 then y else
      if ia : i∈A then (ea ⟨i,ia⟩).val else (eb ⟨i,partition i i2 i4 ia⟩).val
  have f2 : f 1=x := by simp [f]
  have f4 : f 3=y := by simp [f]
  have fA (i : Fin 11) (hi : i∈A) : f i=(ea ⟨i,hi⟩).val := by
    have h2 : i≠1 := by intro h; subst i; simpa [A] using hi
    have h4 : i≠3 := by intro h; subst i; simpa [A] using hi
    simp [f,h2,h4,hi]
  have fB (i : Fin 11) (hi : i∈B) : f i=(eb ⟨i,hi⟩).val := by
    have h2 : i≠1 := by intro h; subst i; simpa [B] using hi
    have h4 : i≠3 := by intro h; subst i; simpa [B] using hi
    have ha : i∉A := by fin_cases i <;> simp_all [A,B]
    simp [f,h2,h4,ha]
  have fmA (i : Fin 11) (hi : i∈A) : f i∈U := by rw [fA i hi]; exact (ea _).property
  have fmB (i : Fin 11) (hi : i∈B) : f i∈V := by rw [fB i hi]; exact (eb _).property
  have fS (i : Fin 11) (i2 : i≠1) (i4 : i≠3) : f i∈S := by
    by_cases ha : i∈A
    · exact hUS (fmA i ha)
    · exact (mem_sdiff.mp (fmB i (partition i i2 i4 ha))).1
  have inj : Function.Injective f := by
    intro i j h
    by_cases i2 : i=1
    · subst i
      by_cases j2 : j=1
      · exact j2.symm
      by_cases j4 : j=3
      · subst j; rw [f2,f4] at h; exact (hxy h).elim
      · exact (hx (by simpa [←h,f2] using fS j j2 j4)).elim
    by_cases i4 : i=3
    · subst i
      by_cases j2 : j=1
      · subst j; rw [f4,f2] at h; exact (hxy h.symm).elim
      by_cases j4 : j=3
      · exact j4.symm
      · exact (hy (by simpa [←h,f4] using fS j j2 j4)).elim
    by_cases j2 : j=1
    · subst j; exact (hx (by simpa [h,f2] using fS i i2 i4)).elim
    by_cases j4 : j=3
    · subst j; exact (hy (by simpa [h,f4] using fS i i2 i4)).elim
    by_cases ia : i∈A <;> by_cases ja : j∈A
    · rw [fA i ia,fA j ja] at h
      exact congrArg Subtype.val (ea.injective (Subtype.ext h))
    · have hh := (mem_sdiff.mp (fmB j (partition j j2 j4 ja))).2
      exact (hh (h ▸ fmA i ia)).elim
    · have hh := (mem_sdiff.mp (fmB i (partition i i2 i4 ia))).2
      exact (hh (h.symm ▸ fmA j ja)).elim
    · rw [fB i (partition i i2 i4 ia),fB j (partition j j2 j4 ja)] at h
      exact congrArg Subtype.val (eb.injective (Subtype.ext h))
  have hsafe (i : Fin 11) (hi : i∈B) : ¬C.Adj x (f i) ∧ ¬C.Adj y (f i) := by
    have hv := mem_sdiff.mp (fmB i hi)
    have hnf : f i∉F := fun hf => hv.2 (mem_union_left _ hf)
    simp [F,hv.1] at hnf
    exact hnf
  have edge (i j : Fin 11) (h : G.Adj i j) : ¬ C.Adj (f i) (f j) := by
    by_cases i2 : i=1
    · subst i
      by_cases j2 : j=1
      · subst j; exact (h.ne rfl).elim
      by_cases j4 : j=3
      · subst j; simpa [f2,f4] using hN
      by_cases ja : j∈A
      · exact ((ga j ja).1 h).elim
      · simpa [f2] using (hsafe j (partition j j2 j4 ja)).1
    by_cases i4 : i=3
    · subst i
      by_cases j2 : j=1
      · subst j; simpa [f2,f4,C.adj_comm] using hN
      by_cases j4 : j=3
      · subst j; exact (h.ne rfl).elim
      by_cases ja : j∈A
      · exact ((ga j ja).2 h).elim
      · simpa [f4] using (hsafe j (partition j j2 j4 ja)).2
    by_cases j2 : j=1
    · subst j
      by_cases ia : i∈A
      · exact ((ga i ia).1 h.symm).elim
      · simpa [f2,C.adj_comm] using (hsafe i (partition i i2 i4 ia)).1
    by_cases j4 : j=3
    · subst j
      by_cases ia : i∈A
      · exact ((ga i ia).2 h.symm).elim
      · simpa [f4,C.adj_comm] using (hsafe i (partition i i2 i4 ia)).2
    exact hI (fS i i2 i4) (fS j j2 j4) (fun he=>h.ne (inj he))
  exact ⟨⟨⟨f,fun h => (compl_adj C _ _).mpr ⟨fun he=>h.ne (inj he),edge _ _ h⟩⟩,inj⟩⟩



theorem attachment_complement (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=10) (x y : Fin 21) (hxy : C.Adj x y)
    (hx : 5≤(S.filter (C.Adj x)).card) (hy : 5≤(S.filter (C.Adj y)).card) :
    (S.filter (C.Adj x)).card=5 ∧ (S.filter (C.Adj y)).card=5 ∧
    S.filter (C.Adj y) = S \ S.filter (C.Adj x) := by
  classical
  let A := S.filter (C.Adj x)
  let B := S.filter (C.Adj y)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact (C.isIndepSet_neighborSet_of_triangleFree ht z)
      (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm hxy.ne hxy
  have hs : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hb : A.card+B.card≤10 := by
    rw [←card_union_of_disjoint hd,←hS]
    exact card_le_card hs
  change 5≤A.card at hx
  change 5≤B.card at hy
  have ha : A.card=5 := by omega
  have hb' : B.card=5 := by omega
  change A.card=5 ∧ B.card=5 ∧ B=S\A
  refine ⟨ha,hb',?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun ha' => disjoint_left.mp hd ha' hz⟩
  · rw [card_sdiff_of_subset (filter_subset _ _),hS,ha,hb']

theorem shared_five_copy (G : SimpleGraph (Fin 11))
    (ga : ∀ i ∈ ({0,2,4,7} : Finset (Fin 11)), ¬G.Adj 1 i ∧ ¬G.Adj 3 i)
    (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (hS : S.card=10)
    (hi : C.IsIndepSet (S : Set (Fin 21))) (x y : Fin 21)
    (hx : x∉S) (hy : y∉S) (hxy : x≠y) (hn : ¬C.Adj x y)
    (he : S.filter (C.Adj x)=S.filter (C.Adj y))
    (hc : (S.filter (C.Adj x)).card=5) : G ⊑ Cᶜ := by
  classical
  have hpos : 0<(S.filter (C.Adj x)).card := by omega
  obtain ⟨z,hz⟩:=card_pos.mp hpos
  have hs : (S.erase z).card=9 := by
    rw [card_erase_of_mem (mem_filter.mp hz).1,hS]
  apply independent_nine_shared G ga C (S.erase z) x y hs
    (hi.mono (erase_subset _ _)) (fun h=>hx (mem_erase.mp h).2)
    (fun h=>hy (mem_erase.mp h).2) hxy hn
  have hF : (S.erase z).filter (fun t=>C.Adj x t ∨ C.Adj y t) =
      (S.filter (C.Adj x)).erase z := by
    ext t
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨htz,htS⟩,ht⟩
      refine ⟨htz,htS,?_⟩
      rcases ht with ht|ht
      · exact ht
      · exact (mem_filter.mp (he.symm ▸ mem_filter.mpr ⟨htS,ht⟩)).2
    · rintro ⟨htz,htS,ht⟩
      exact ⟨⟨htz,htS⟩,Or.inl ht⟩
  rw [hF,card_erase_of_mem hz,hc]

theorem outside_path_copy (G : SimpleGraph (Fin 11))
    (ga : ∀ i ∈ ({0,2,4,7} : Finset (Fin 11)), ¬G.Adj 1 i ∧ ¬G.Adj 3 i)
    (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=10)
    (hi : C.IsIndepSet (S : Set (Fin 21)))
    (ha : ∀ x, x∉S → 5≤(S.filter (C.Adj x)).card)
    (x y z : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S)
    (hxy : C.Adj x y) (hxz : C.Adj x z) (hyz : y≠z) : G ⊑ Cᶜ := by
  classical
  obtain ⟨_,hcy,he1⟩:=attachment_complement C ht S hS x y hxy (ha x hx) (ha y hy)
  obtain ⟨_,_,he2⟩:=attachment_complement C ht S hS x z hxz (ha x hx) (ha z hz)
  exact shared_five_copy G ga C S hS hi y z hy hz hyz
    (C.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz) (he1.trans he2.symm) hcy


/-- Low independence number, and hence maximum degree at most nine. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Independence number ten, with no repeated size-five attachments and
only matching edges outside each independent ten-set. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤10) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤10) →
    (∃ S : Finset (Fin 21), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ (S : Finset (Fin 21)) (x : Fin 21), S.card=10 → x∉S →
      C.IsIndepSet (S : Set (Fin 21)) → 5≤(S.filter (C.Adj x)).card) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=10 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      (S.filter (C.Adj x)).card=5 → S.filter (C.Adj x) ≠ S.filter (C.Adj y)) →
    (∀ (S : Finset (Fin 21)) (x y z : Fin 21), S.card=10 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → z∉S →
      C.Adj x y → C.Adj x z → y=z) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 →
  OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 C ht hd ha
  let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  have ga (i : Fin 11) (hi : i∈({0,2,4,7} : Finset (Fin 11))) : ¬G.Adj 1 i ∧ ¬G.Adj 3 i := by
    fin_cases i <;> simp_all [G] <;> decide
  by_cases h : ∃ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) ∧ 11≤S.card
  · obtain ⟨S,hi,hc⟩:=h
    exact independent_copy G C S hi (by simpa using hc)
  · have h10 : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤10 := by
      intro S hi
      by_contra! hc
      exact h ⟨S,hi,by omega⟩
    by_cases he : ∃ S : Finset (Fin 21), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21))
    · by_cases b : ∃ (S : Finset (Fin 21)) (x y : Fin 21), S.card=10 ∧
          C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ x≠y ∧
          (S.filter (C.Adj x)).card=5 ∧ S.filter (C.Adj x)=S.filter (C.Adj y)
      · obtain ⟨S,x,y,hS,hi,hx,hy,hxy,hc,heq⟩:=b
        have hn : ¬C.Adj x y := by
          intro hA
          have hpos : 0<(S.filter (C.Adj x)).card := by omega
          obtain ⟨z,hz⟩:=card_pos.mp hpos
          have hz' : z∈S.filter (C.Adj y) := heq ▸ hz
          exact (C.isIndepSet_neighborSet_of_triangleFree ht z)
            (mem_filter.mp hz).2.symm (mem_filter.mp hz').2.symm hxy hA
        exact shared_five_copy G ga C S hS hi x y hx hy hxy hn heq hc
      · apply h2 C ht hd h10 he ha
        · intro S x y hS hi hx hy hxy hc heq
          exact b ⟨S,x,y,hS,hi,hx,hy,hxy,hc,heq⟩
        · intro S x y z hS hi hx hy hz hxy hxz
          by_contra hyz
          obtain ⟨_,hyc,he1⟩:=attachment_complement C ht S hS x y hxy (ha S x hS hx hi) (ha S y hS hy hi)
          obtain ⟨_,_,he2⟩:=attachment_complement C ht S hS x z hxz (ha S x hS hx hi) (ha S z hS hz hi)
          exact b ⟨S,y,z,hS,hi,hy,hz,hyz,hyc,he1.trans he2.symm⟩
    · have h9 : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9 := by
        intro S hi
        have := h10 S hi
        by_contra! hc
        exact he ⟨S,by omega,hi⟩
      apply h1 C ht _ h9
      intro v
      apply h9 (univ.filter (C.Adj v))
      apply (C.isIndepSet_neighborSet_of_triangleFree ht v).mono
      intro a ha'
      exact (mem_filter.mp ha').2

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1
