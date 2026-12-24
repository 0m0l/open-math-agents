import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Triple-attachment pruning and the extremal exterior matching case. -/
open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1
theorem slot_card (i : Fin 7) : ((univ : Finset (Fin 11)).filter (fun j=>(![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=i)).card=(![1,1,1,1,3,2,2] : Fin 7 → ℕ) i := by
  fin_cases i <;> decide
/-- No required edge runs from an exterior (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) to a (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) in its attachment set. -/
theorem allowed (i j : Fin 11) (h : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)).Adj i j) :
  ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=0 ∨ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=1 → (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠3 ∧ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠4) ∧
  ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=2 → (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠3 ∧ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠5) := by
  have hh : ∀ i j : Fin 11,
      (i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false) →
      ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=0 ∨ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=1 → (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠3 ∧ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠4) ∧
      ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=2 → (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠3 ∧ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j≠5) := by decide
  exact hh i j h

set_option maxHeartbeats 1000000 in
theorem triple_eight (C : SimpleGraph (Fin 21)) (S U W : Finset (Fin 21))
    (x y z : Fin 21) (hS : S.card=8) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (hUS : U⊆S) (hWS : W⊆S) (hU : U.card=4) (hW : W.card=3)
    (hI : (U∩W).card=1)
    (hx : x∉S) (hy : y∉S) (hz : z∉S) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hnxy : ¬C.Adj x y) (hnxz : ¬C.Adj x z) (hnyz : ¬C.Adj y z)
    (hax : ∀ t∈S,C.Adj x t → t∈U) (hay : ∀ t∈S,C.Adj y t → t∈U)
    (haz : ∀ t∈S,C.Adj z t → t∈W) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  let B : Fin 7 → Finset (Fin 21) := ![{x},{y},{z},U∩W,U\W,W\U,S\(U∪W)]
  have hUW : (U∪W).card=6 := by
    have := card_union_add_card_inter U W
    omega
  have hU' : (U\W).card=3 := by rw [card_sdiff,inter_comm W U]; omega
  have hW' : (W\U).card=2 := by rw [card_sdiff]; omega
  have hR : (S\(U∪W)).card=2 := by
    rw [card_sdiff_of_subset (union_subset hUS hWS),hS,hUW]
  have hc (i : Fin 7) : (B i).card=(![1,1,1,1,3,2,2] : Fin 7 → ℕ) i := by
    fin_cases i <;> simp [B,hI,hU',hW',hR]
  have Bdisj (i j : Fin 7) (hne : i≠j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro t hit hjt
    have hu : t∈U→t∈S := fun h=>hUS h
    have hw : t∈W→t∈S := fun h=>hWS h
    fin_cases i <;> fin_cases j <;> simp_all [B] <;> tauto
  let A (i : Fin 7) := (univ : Finset (Fin 11)).filter (fun j=>(![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=i)
  have hAc (i : Fin 7) : (A i).card=(![1,1,1,1,3,2,2] : Fin 7 → ℕ) i := by
    convert slot_card i using 1 <;> congr 4 <;> apply Subsingleton.elim
  let e (i : Fin 7) : A i ≃ B i := Finset.equivOfCardEq ((hAc i).trans (hc i).symm)
  let a (i : Fin 11) : A ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i) := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let f (i : Fin 11) : Fin 21 := (e ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i) (a i)).val
  have fm (i : Fin 11) : f i∈B ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i) := (e ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i) (a i)).property
  have inj : Function.Injective f := by
    intro i j he
    have hs : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=(![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j := by
      by_contra hn
      exact Finset.disjoint_left.mp (Bdisj _ _ hn) (fm i) (he.symm ▸ fm j)
    have eq : ∀ k (u v : A k), (e k u).val=(e k v).val → u.val=v.val :=
      fun k u v h=> congrArg Subtype.val ((e k).injective (Subtype.ext h))
    unfold f at he
    have hEq : ∀ (ki kj : Fin 7) (u : A ki) (v : A kj),
      ki=kj → (e ki u).val=(e kj v).val → u.val=v.val := by
      intro ki kj u v h h'
      subst kj
      exact eq _ _ _ h'
    exact hEq ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i) ((![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j) (a i) (a j) hs he
  have f0 (i : Fin 11) (h : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=0) : f i=x := by
    have := fm i; rw [h] at this; simpa [B] using this
  have f1 (i : Fin 11) (h : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=1) : f i=y := by
    have := fm i; rw [h] at this; simpa [B] using this
  have f2 (i : Fin 11) (h : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=2) : f i=z := by
    have := fm i; rw [h] at this; simpa [B] using this
  have fS (i : Fin 11) (h0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i≠0) (h1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i≠1) (h2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i≠2) : f i∈S := by
    have h := fm i
    generalize he : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=k at *
    fin_cases k <;> simp_all [B] <;> tauto
  have fU (i : Fin 11) (hs : f i∈S) (hu : f i∈U) : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=3 ∨ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=4 := by
    have h := fm i
    generalize he : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=k at *
    fin_cases k <;> simp_all [B] <;> tauto
  have fW (i : Fin 11) (hs : f i∈S) (hw : f i∈W) : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=3 ∨ (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=5 := by
    have h := fm i
    generalize he : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=k at *
    fin_cases k <;> simp_all [B] <;> tauto
  have edge (i j : Fin 11) (h : G.Adj i j) : ¬C.Adj (f i) (f j) := by
    intro hc
    by_cases i0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=0
    · rw [f0 i i0] at hc
      by_cases j0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=0
      · have hh : C.Adj x x := by simpa [f0 j j0] using hc
        exact hh.ne rfl
      by_cases j1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=1
      · exact hnxy (by simpa [f1 j j1] using hc)
      by_cases j2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=2
      · exact hnxz (by simpa [f2 j j2] using hc)
      have hs := fS j j0 j1 j2
      exact (fU j hs (hax _ hs hc)).elim (allowed i j h |>.1 (Or.inl i0)).1
        (allowed i j h |>.1 (Or.inl i0)).2
    by_cases i1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=1
    · rw [f1 i i1] at hc
      by_cases j0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=0
      · exact hnxy (by simpa [f0 j j0] using hc.symm)
      by_cases j1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=1
      · have hh : C.Adj y y := by simpa [f1 j j1] using hc
        exact hh.ne rfl
      by_cases j2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=2
      · exact hnyz (by simpa [f2 j j2] using hc)
      have hs := fS j j0 j1 j2
      exact (fU j hs (hay _ hs hc)).elim (allowed i j h |>.1 (Or.inr i1)).1
        (allowed i j h |>.1 (Or.inr i1)).2
    by_cases i2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) i=2
    · rw [f2 i i2] at hc
      by_cases j0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=0
      · exact hnxz (by simpa [f0 j j0] using hc.symm)
      by_cases j1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=1
      · exact hnyz (by simpa [f1 j j1] using hc.symm)
      by_cases j2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=2
      · have hh : C.Adj z z := by simpa [f2 j j2] using hc
        exact hh.ne rfl
      have hs := fS j j0 j1 j2
      exact (fW j hs (haz _ hs hc)).elim (allowed i j h |>.2 i2).1
        (allowed i j h |>.2 i2).2
    have hs := fS i i0 i1 i2
    by_cases j0 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=0
    · have hC := hc.symm; rw [f0 j j0] at hC
      exact (fU i hs (hax _ hs hC)).elim (allowed j i h.symm |>.1 (Or.inl j0)).1
        (allowed j i h.symm |>.1 (Or.inl j0)).2
    by_cases j1 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=1
    · have hC := hc.symm; rw [f1 j j1] at hC
      exact (fU i hs (hay _ hs hC)).elim (allowed j i h.symm |>.1 (Or.inr j1)).1
        (allowed j i h.symm |>.1 (Or.inr j1)).2
    by_cases j2 : (![4,0,4,1,3,2,5,4,5,6,6] : Fin 11 → Fin 7) j=2
    · have hC := hc.symm; rw [f2 j j2] at hC
      exact (fW i hs (haz _ hs hC)).elim (allowed j i h.symm |>.2 j2).1
        (allowed j i h.symm |>.2 j2).2
    exact hi hs (fS j j0 j1 j2) (fun he=>h.ne (inj he)) hc
  exact ⟨⟨⟨f,fun h => (compl_adj C _ _).mpr ⟨fun he=>h.ne (inj he),edge _ _ h⟩⟩,inj⟩⟩

open scoped Classical in
/-- A pair of nearly equal five-attachments and a third balanced attachment
    suffice, even when all three attachments are distinct. -/
theorem triple_ten (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (x y z : Fin 21) (hS : S.card=10) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (hx : x∉S) (hy : y∉S) (hz : z∉S) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hnxy : ¬C.Adj x y) (hnxz : ¬C.Adj x z) (hnyz : ¬C.Adj y z)
    (hU : (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card=6)
    (hW : (S.filter (C.Adj z)).card=5)
    (hI : (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card=3) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let U := S.filter (fun t=>C.Adj x t ∨ C.Adj y t)
  let W := S.filter (C.Adj z)
  have hUW : U∩W=S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t) := by
    ext t; simp [U,W]; tauto
  have hIc : (U∩W).card=3 := hUW ▸ hI
  obtain ⟨Q,hQ,hQc⟩ := exists_subset_card_eq (show 2≤(U∩W).card by omega)
  let R := S\Q
  let A := U\Q
  let B := W\Q
  have hQS : Q⊆S := hQ.trans (inter_subset_left.trans (filter_subset _ _))
  have hRc : R.card=8 := by rw [card_sdiff_of_subset hQS,hS,hQc]
  have hAc : A.card=4 := by rw [card_sdiff_of_subset (hQ.trans inter_subset_left),hU,hQc]
  have hBc : B.card=3 := by rw [card_sdiff_of_subset (hQ.trans inter_subset_right),hW,hQc]
  have hAB : A∩B=(U∩W)\Q := by ext t; simp [A,B]; tauto
  have hABc : (A∩B).card=1 := by rw [hAB,card_sdiff_of_subset hQ,hIc,hQc]
  have ha : A⊆R := by intro t ht; exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ht).1).1,(mem_sdiff.mp ht).2⟩
  have hb : B⊆R := by intro t ht; exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp ht).1).1,(mem_sdiff.mp ht).2⟩
  apply triple_eight C R A B x y z hRc (hi.mono sdiff_subset) ha hb hAc hBc hABc
    (fun h=>hx (mem_sdiff.mp h).1) (fun h=>hy (mem_sdiff.mp h).1)
    (fun h=>hz (mem_sdiff.mp h).1) hxy hxz hyz hnxy hnxz hnyz
  · intro t ht hadj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp ht).1,Or.inl hadj⟩,(mem_sdiff.mp ht).2⟩
  · intro t ht hadj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp ht).1,Or.inr hadj⟩,(mem_sdiff.mp ht).2⟩
  · intro t ht hadj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hadj⟩,(mem_sdiff.mp ht).2⟩

open scoped Classical in
theorem five_edges_at_most_one_high
    (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=10) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (ha : ∀ x, x∉S → 5≤(S.filter (C.Adj x)).card)
    (hm : ∀ x y z : Fin 21, x∉S → y∉S → z∉S → C.Adj x y → C.Adj x z → y=z)
    (e : Fin 5 × Fin 2 ↪ Fin 21) (he : ∀ p, e p∉S)
    (hedge : ∀ i : Fin 5, C.Adj (e (i,0)) (e (i,1))) :
    ∀ v w : Fin 21, 7≤(univ.filter (C.Adj v)).card →
      7≤(univ.filter (C.Adj w)).card → v=w := by
  classical
  let M := (univ : Finset (Fin 5 × Fin 2)).image e
  let R := (univ : Finset (Fin 21))\(S∪M)
  have hMc : M.card=10 := by
    rw [card_image_of_injective _ e.injective,card_univ]
    decide
  have hdis : Disjoint S M := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv'
    exact he p hv
  have hRc : R.card=1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_union_of_disjoint hdis,hS,hMc]
  have bound (v : Fin 21) (hv : v∈S∪M) : (univ.filter (C.Adj v)).card≤6 := by
    rcases mem_union.mp hv with hs|hmv
    · let Q := (univ : Finset (Fin 5 × Fin 2)).filter (fun p=>C.Adj v (e p))
      have hQ : Q.card≤5 := by
        have hl : Q.card≤(univ : Finset (Fin 5)).card := by
          apply card_le_card_of_injOn Prod.fst (fun _ _=>mem_univ _)
          intro a ha' b hb' hab
          have ha'' : C.Adj v (e a) := (mem_filter.mp ha').2
          have hb'' : C.Adj v (e b) := (mem_filter.mp hb').2
          have hh : a.2=b.2 := by
            by_contra hn
            obtain ⟨i,j⟩:=a
            obtain ⟨i',j'⟩:=b
            change i=i' at hab
            subst i'
            change j≠j' at hn
            fin_cases j <;> fin_cases j' <;> simp_all
            · exact (C.isIndepSet_neighborSet_of_triangleFree ht v) ha'' hb'' (e.injective.ne (by simp)) (hedge i)
            · exact (C.isIndepSet_neighborSet_of_triangleFree ht v) ha'' hb'' (e.injective.ne (by simp)) (hedge i).symm
          exact Prod.ext hab hh
        simpa using hl
      have hsub : (univ.filter (C.Adj v)) ⊆ Q.image e ∪ R := by
        intro t htt
        have hadj := (mem_filter.mp htt).2
        have hts : t∉S := fun h=>hi hs h hadj.ne hadj
        by_cases htm : t∈M
        · obtain ⟨p,_,rfl⟩:=mem_image.mp htm
          exact mem_union_left _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hadj⟩,rfl⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_union.mp h).elim hts htm⟩)
      have hcard := card_le_card hsub
      have hcard' := card_union_le (Q.image e) R
      have himage : (Q.image e).card=Q.card := card_image_of_injective _ e.injective
      omega
    · obtain ⟨⟨i,j⟩,_,rfl⟩:=mem_image.mp hmv
      let u := e (i,1-j)
      have hu : u∉S := he _
      have hv' : e (i,j)∉S := he _
      have hadj : C.Adj (e (i,j)) u := by
        fin_cases j
        · exact hedge i
        · exact (hedge i).symm
      have hattach := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1.attachment_complement
        C ht S hS (e (i,j)) u hadj (ha _ hv') (ha _ hu)
      have hsub : (univ.filter (C.Adj (e (i,j))))⊆(S.filter (C.Adj (e (i,j)))) ∪ {u} := by
        intro t ht'
        have hvt := (mem_filter.mp ht').2
        by_cases hts : t∈S
        · exact mem_union_left _ (mem_filter.mpr ⟨hts,hvt⟩)
        · exact mem_union_right _ (mem_singleton.mpr (hm _ _ _ hv' hts hu hvt hadj))
      have hcard := card_le_card hsub
      have hcard' := card_union_le (S.filter (C.Adj (e (i,j)))) {u}
      have hc : ({u} : Finset (Fin 21)).card=1 := card_singleton _
      omega
  intro v w hv hw
  have hvr : v∈R := mem_sdiff.mpr ⟨mem_univ _,fun h=>by have := bound v h; omega⟩
  have hwr : w∈R := mem_sdiff.mpr ⟨mem_univ _,fun h=>by have := bound w h; omega⟩
  by_contra hn
  have hh : ({v,w} : Finset (Fin 21)).card≤R.card := card_le_card (by intro t ht; simp only [mem_insert,mem_singleton] at ht; rcases ht with rfl|rfl; exact hvr; exact hwr)
  rw [card_insert_of_notMem (by simpa using hn),card_singleton,hRc] at hh
  omega

open scoped Classical

/-- No independent ten-set has five disjoint edges outside it. -/
def H1 : Prop :=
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
      (¬ ∃ (S : Finset (Fin 21)) (x y z : Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ z∉S ∧
        x≠y ∧ x≠z ∧ y≠z ∧ ¬C.Adj x y ∧ ¬C.Adj x z ∧ ¬C.Adj y z ∧
        (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card=6 ∧
        (S.filter (C.Adj z)).card=5 ∧
        (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card=3) →
      (¬ ∃ (S : Finset (Fin 21)) (e : Fin 5 × Fin 2 ↪ Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
        (∀ p, e p∉S) ∧ (∀ i : Fin 5, C.Adj (e (i,0)) (e (i,1)))) →
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Some independent ten-set has five disjoint exterior edges. Hence at most
one vertex of the whole host can have degree seven or higher. -/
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
      (¬ ∃ (S : Finset (Fin 21)) (x y z : Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ z∉S ∧
        x≠y ∧ x≠z ∧ y≠z ∧ ¬C.Adj x y ∧ ¬C.Adj x z ∧ ¬C.Adj y z ∧
        (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card=6 ∧
        (S.filter (C.Adj z)).card=5 ∧
        (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card=3) →
      (∃ (S : Finset (Fin 21)) (e : Fin 5 × Fin 2 ↪ Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
        (∀ p, e p∉S) ∧ (∀ i : Fin 5, C.Adj (e (i,0)) (e (i,1)))) →
      (∀ v w : Fin 21, 7≤(univ.filter (C.Adj v)).card →
        7≤(univ.filter (C.Adj w)).card → v=w) →
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro h1 h2 C ht hd hα he ha hneq hm
  let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
  change G ⊑ Cᶜ
  by_cases h : ∃ (S : Finset (Fin 21)) (x y z : Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ x∉S ∧ y∉S ∧ z∉S ∧
        x≠y ∧ x≠z ∧ y≠z ∧ ¬C.Adj x y ∧ ¬C.Adj x z ∧ ¬C.Adj y z ∧
        (S.filter (fun t=>C.Adj x t ∨ C.Adj y t)).card=6 ∧
        (S.filter (C.Adj z)).card=5 ∧
        (S.filter (fun t=>(C.Adj x t ∨ C.Adj y t) ∧ C.Adj z t)).card=3
  · obtain ⟨S,x,y,z,hS,hi,hx,hy,hz,hxy,hxz,hyz,hnxy,hnxz,hnyz,hU,hW,hI⟩:=h
    exact triple_ten C S x y z hS hi hx hy hz hxy hxz hyz hnxy hnxz hnyz hU hW hI
  · by_cases hfull : ∃ (S : Finset (Fin 21)) (e : Fin 5 × Fin 2 ↪ Fin 21),
        S.card=10 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
        (∀ p, e p∉S) ∧ (∀ i : Fin 5, C.Adj (e (i,0)) (e (i,1)))
    · obtain ⟨S,e,hS,hi,he',hedge⟩:=hfull
      have hd7 := five_edges_at_most_one_high C ht S hS hi (fun x hx=>ha S x hS hx hi)
        (fun x y z hx hy hz hxy hxz=>hm S x y z hS hi hx hy hz hxy hxz)
        e he' hedge
      exact h2 C ht hd hα he ha hneq hm h ⟨S,e,hS,hi,he',hedge⟩ hd7
    · exact h1 C ht hd hα he ha hneq hm h hfull

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1
