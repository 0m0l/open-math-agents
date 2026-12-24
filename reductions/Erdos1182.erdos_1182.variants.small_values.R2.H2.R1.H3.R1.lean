import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1
import Mathlib
-- Credit: @kumagi
/-! High-degree pruning for the two order-eleven finite Ramsey certificates.
The parent reduction is by @CharlesDardaman. The pruning uses independent
neighbor sets and a one-vertex attachment, as verified in the independent
local high-degree development. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1

theorem independent_copy {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (C : SimpleGraph W) (S : Finset W)
    (hS : C.IsIndepSet (S : Set W)) (hc : Fintype.card V ≤ S.card) :
    G ⊑ Cᶜ := by
  classical
  obtain ⟨T,hT,hcard⟩:=exists_subset_card_eq hc
  let eq : V ≃ T := Fintype.equivOfCardEq (by simp [hcard])
  let f : V → W := fun x => (eq x).val
  have hf : Function.Injective f := fun x y h=>eq.injective (Subtype.ext h)
  exact ⟨⟨⟨f,fun h => (compl_adj C _ _).mpr
    ⟨fun he=>h.ne (hf he),fun he=>hS (hT (eq _).property) (hT (eq _).property) (fun hh=>h.ne (hf hh)) he⟩⟩,hf⟩⟩

theorem high_degree_structure (C : SimpleGraph (Fin 21))
    (ht : C.CliqueFree 3) (v : Fin 21)
    (hv : 10 ≤ (univ.filter (C.Adj v)).card) :
    (∃ S : Finset (Fin 21), S.card=11 ∧ C.IsIndepSet (S : Set (Fin 21))) ∨
    ∃ (S : Finset (Fin 21)) (x : Fin 21), S.card=10 ∧ x∉S ∧
      C.IsIndepSet (S : Set (Fin 21)) ∧ (S.filter (C.Adj x)).card≤5 := by
  classical
  obtain ⟨S,hs,hsc⟩ := exists_subset_card_eq hv
  have hI : C.IsIndepSet (S : Set (Fin 21)) := by
    apply (C.isIndepSet_neighborSet_of_triangleFree ht v).mono
    intro a ha
    exact (mem_filter.mp (hs ha)).2
  let T := (univ : Finset (Fin 21)) \ S
  have hTc : T.card=11 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hsc]
  by_cases hTI : C.IsIndepSet (T : Set (Fin 21))
  · exact Or.inl ⟨T,hTc,hTI⟩
  · right
    rw [SimpleGraph.isIndepSet_iff,Set.Pairwise] at hTI
    push Not at hTI
    obtain ⟨x,hx,y,hy,_,hxy⟩:=hTI
    have hxS : x∉S := (mem_sdiff.mp hx).2
    have hyS : y∉S := (mem_sdiff.mp hy).2
    have hno : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
      apply Finset.disjoint_left.mpr
      intro z hzx hzy
      have hzx' := (mem_filter.mp hzx).2
      have hzy' := (mem_filter.mp hzy).2
      exact (C.isIndepSet_neighborSet_of_triangleFree ht z) hzx'.symm hzy'.symm hxy.ne hxy
    have hb : (S.filter (C.Adj x)).card+(S.filter (C.Adj y)).card≤10 := by
      rw [←card_union_of_disjoint hno,←hsc]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    by_cases h : (S.filter (C.Adj x)).card≤5
    · exact ⟨S,x,hsc,hxS,hI,h⟩
    · exact ⟨S,y,hsc,hyS,hI,by omega⟩

theorem independent_plus_one (G : SimpleGraph (Fin 11)) (C : SimpleGraph (Fin 21))
    (a : Fin 11) (S : Finset (Fin 21)) (x : Fin 21)
    (hS : S.card=10) (hx : x∉S) (hind : C.IsIndepSet (S : Set (Fin 21)))
    (hdeg : (univ.filter (G.Adj a)).card + (S.filter (C.Adj x)).card ≤ 10) :
    G ⊑ Cᶜ := by
  classical
  let A := (univ : Finset (Fin 11)).filter (G.Adj a)
  let B := ((univ : Finset (Fin 11)).erase a) \ A
  let Good := S.filter fun z=>¬C.Adj x z
  have hA0 : a∉A := by simp [A]
  have hA : A ⊆ (univ : Finset (Fin 11)).erase a := by
    intro z hz
    have hz' := (mem_filter.mp hz).2
    exact mem_erase.mpr ⟨hz'.ne.symm,mem_univ _⟩
  have hBc : B.card=10-A.card := by
    rw [card_sdiff_of_subset hA,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  change A.card + (S.filter (C.Adj x)).card ≤ 10 at hdeg
  have hGc : A.card≤Good.card := by
    have he : Good=S \ (S.filter (C.Adj x)) := by ext z; simp [Good]; tauto
    rw [he,card_sdiff_of_subset (filter_subset _ _),hS]
    omega
  obtain ⟨U,hUG,hUc⟩ := exists_subset_card_eq hGc
  let V := S \ U
  have hUS : U⊆S := hUG.trans (filter_subset _ _)
  have hVc : V.card=B.card := by rw [card_sdiff_of_subset hUS,hS,hUc,hBc]
  let eA : A ≃ U := Finset.equivOfCardEq hUc.symm
  let eB : B ≃ V := Finset.equivOfCardEq hVc.symm
  have hBmem (i : Fin 11) (hia : i≠a) (hiA : i∉A) : i∈B :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨hia,mem_univ _⟩,hiA⟩
  let f (i : Fin 11) : Fin 21 :=
    if h : i=a then x else if hi : i∈A then (eA ⟨i,hi⟩).val
      else (eB ⟨i,hBmem i h hi⟩).val
  have fa : f a=x := by simp [f]
  have fA (i : Fin 11) (hi : i∈A) : f i=(eA ⟨i,hi⟩).val := by
    have hn : i≠a := fun h=>hA0 (h ▸ hi)
    simp [f,hn,hi]
  have fB (i : Fin 11) (hi : i∈B) : f i=(eB ⟨i,hi⟩).val := by
    have hi' := mem_sdiff.mp hi
    simp [f,(mem_erase.mp hi'.1).1,hi'.2]
  have hSmap (i : Fin 11) (hi : i≠a) : f i∈S := by
    by_cases h : i∈A
    · rw [fA i h]
      exact hUS (eA _).property
    · rw [fB i (hBmem i hi h)]
      exact (mem_sdiff.mp (eB _).property).1
  have hAmap (i : Fin 11) (hi : i∈A) : f i∈U := by rw [fA i hi]; exact (eA _).property
  have hBmap (i : Fin 11) (hi : i∈B) : f i∉U := by rw [fB i hi]; exact (mem_sdiff.mp (eB _).property).2
  have inj : Function.Injective f := by
    intro i j h
    by_cases hi : i=a
    · subst i
      by_contra hn
      exact hx (fa ▸ h ▸ hSmap j (Ne.symm hn))
    by_cases hj : j=a
    · subst j
      exact False.elim (hx (fa ▸ h ▸ hSmap i hi))
    by_cases hia : i∈A
    · by_cases hja : j∈A
      · rw [fA i hia,fA j hja] at h
        exact congrArg Subtype.val (eA.injective (Subtype.ext h))
      · exact False.elim (hBmap j (hBmem j hj hja) (h ▸ hAmap i hia))
    · by_cases hja : j∈A
      · exact False.elim (hBmap i (hBmem i hi hia) (h.symm ▸ hAmap j hja))
      · rw [fB i (hBmem i hi hia),fB j (hBmem j hj hja)] at h
        exact congrArg Subtype.val (eB.injective (Subtype.ext h))
  refine ⟨⟨⟨f,?_⟩,inj⟩⟩
  intro i j hij
  refine (compl_adj C _ _).mpr ⟨fun he=>hij.ne (inj he),?_⟩
  by_cases hi : i=a
  · subst i
    rw [fa]
    have hja : j∈A := by simp [A,hij]
    exact (mem_filter.mp (hUG (hAmap j hja))).2
  · by_cases hj : j=a
    · subst j
      rw [fa]
      have hia : i∈A := by simp [A,hij.symm]
      exact fun h => (mem_filter.mp (hUG (hAmap i hia))).2 h.symm
    · exact hind (hSmap i hi) (hSmap j hj) (fun he=>hij.ne (inj he))

theorem high_degree_copy (G : SimpleGraph (Fin 11)) (C : SimpleGraph (Fin 21))
    (a : Fin 11) (hg : (univ.filter (G.Adj a)).card≤5)
    (ht : C.CliqueFree 3) (v : Fin 21) (hv : 10≤(univ.filter (C.Adj v)).card) :
    G ⊑ Cᶜ := by
  rcases high_degree_structure C ht v hv with ⟨S,hS,hI⟩|⟨S,x,hS,hx,hI,hd⟩
  · exact independent_copy G C S hI (by simp [hS])
  · exact independent_plus_one G C a S x hS hx hI (by omega)


theorem second_mask_high_degree (C : SimpleGraph (Fin 21))
    (ht : C.CliqueFree 3) (v : Fin 21)
    (hv : 10≤(univ.filter (C.Adj v)).card) :
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  apply high_degree_copy G C 2 _ ht v hv
  have he : (univ.filter (G.Adj 2)) =
      ({4,7,8,9,10} : Finset (Fin 11)) := by
    ext i
    rw [Finset.mem_filter]
    change (i ∈ (univ : Finset (Fin 11)) ∧ (2 : Fin 11) ≠ i ∧
      (9444734656926049394710 : ℕ).testBit ((min (2:Fin 11) i).val*11+(max (2:Fin 11) i).val)=false) ↔ i∈({4, 7, 8, 9, 10} : Finset (Fin 11))
    simp only [mem_univ,true_and,mem_insert,mem_singleton]
    fin_cases i <;> decide
  have hc : (univ.filter (G.Adj 2)).card ≤ 5 := by rw [he]; decide
  convert hc using 1 <;> congr 4 <;> apply Subsingleton.elim

theorem both_masks_degree_eleven (G : SimpleGraph (Fin 11)) (C : SimpleGraph (Fin 21))
    (ht : C.CliqueFree 3) (v : Fin 21)
    (hv : 11≤(univ.filter (C.Adj v)).card) :
    G ⊑ Cᶜ := by
  apply independent_copy G C (univ.filter (C.Adj v))
  · apply (C.isIndepSet_neighborSet_of_triangleFree ht v).mono
    intro a ha
    exact (mem_filter.mp ha).2
  · simpa using hv

theorem first_mask_low_attachment (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (x : Fin 21) (hS : S.card=10) (hx : x∉S) (hind : C.IsIndepSet (S : Set (Fin 21)))
    (hd : (S.filter (C.Adj x)).card≤4) :
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  apply independent_plus_one G C 1 S x hS hx hind
  have he : (univ.filter (G.Adj 1)) =
        ({3,5,6,8,9,10} : Finset (Fin 11)) := by
    ext i
    rw [Finset.mem_filter]
    change (i ∈ (univ : Finset (Fin 11)) ∧ (1 : Fin 11) ≠ i ∧
      (158495020111019088292975255562 : ℕ).testBit ((min (1:Fin 11) i).val*11+(max (1:Fin 11) i).val)=false) ↔ i∈({3, 5, 6, 8, 9, 10} : Finset (Fin 11))
    simp only [mem_univ,true_and,mem_insert,mem_singleton]
    fin_cases i <;> decide
  have hc : (univ.filter (G.Adj 1)).card + (S.filter (C.Adj x)).card ≤ 10 := by
    rw [he]
    have hh : ({3,5,6,8,9,10} : Finset (Fin 11)).card=6 := by decide
    omega
  convert hc using 1 <;> congr 4 <;> apply Subsingleton.elim

/-- The first mask needs only hosts of maximum degree ten with no
independent ten-set having an exterior vertex of attachment at most four. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤10) →
    (∀ (S : Finset (Fin 21)) (x : Fin 21), S.card=10 → x∉S →
      C.IsIndepSet (S : Set (Fin 21)) → 5≤(S.filter (C.Adj x)).card) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- The second mask needs only hosts of maximum degree nine. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    let G : SimpleGraph (Fin 11) :=
      { Adj := fun i j => i ≠ j ∧ (9444734656926049394710 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H3 := by
  intro hfirst hsecond m hm C ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with hm|hm
  · subst m
    by_cases hv : ∃ v,11≤(univ.filter (C.Adj v)).card
    · obtain ⟨v,hv⟩:=hv
      exact both_masks_degree_eleven _ C ht v hv
    · push Not at hv
      by_cases h : ∃ (S : Finset (Fin 21)) (x : Fin 21), S.card=10 ∧ x∉S ∧
          C.IsIndepSet (S : Set (Fin 21)) ∧ (S.filter (C.Adj x)).card≤4
      · obtain ⟨S,x,hS,hx,hi,hd⟩:=h
        exact first_mask_low_attachment C S x hS hx hi hd
      · apply hfirst C ht (fun v=>by have :=hv v; omega)
        intro S x hS hx hi
        by_contra! hh
        exact h ⟨S,x,hS,hx,hi,by omega⟩
  · subst m
    by_cases hv : ∃ v,10≤(univ.filter (C.Adj v)).card
    · obtain ⟨v,hv⟩:=hv
      exact second_mask_high_degree C ht v hv
    · push Not at hv
      exact hsecond C ht (fun v=>by have :=hv v; omega)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1
