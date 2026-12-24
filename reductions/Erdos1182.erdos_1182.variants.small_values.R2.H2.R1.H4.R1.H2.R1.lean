import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1
import Mathlib
-- Credit: @kumagi
/-! Pruning all four masks by the number of branching vertices in a thirteen-set.
The larger private leaf set of two branching centres becomes isolated after
deleting its centre, providing the additional space required by the four masks. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1
/-- A finite graph of maximum degree one can be listed in consecutive pairs,
with its isolated vertices following the pairs. -/
theorem pair_order (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
    ∃ l : List (Fin 23), l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
        C.Adj l[i] l[j] → i/2=j/2 := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hE : ∃ x∈T, ∃ y∈T, C.Adj x y
    · obtain ⟨x,hx,y,hy,hxy⟩ := hE
      let U := (T.erase x).erase y
      have hus : U⊂T := by
        apply Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      have hu : U⊆T := hus.subset
      obtain ⟨l,hn,hl,hord⟩ := ih U hus (fun a b c ha hb hc hab hac =>
        hm a b c (hu ha) (hu hb) (hu hc) hab hac)
      have hxn : x∉l := by
        intro h
        have h' : x∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      have hyn : y∉l := by
        intro h
        have h' : y∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      refine ⟨x::y::l, by simp [hxn,hyn,hxy.ne,hn], ?_,?_⟩
      · rw [List.toFinset_cons,List.toFinset_cons,hl]
        ext a
        simp only [mem_insert,U,mem_erase]
        by_cases hax : a=x <;> by_cases hay : a=y <;> simp_all
      · intro i j hi hj hAdj
        have hlen : (x::y::l).length=l.length+2 := by simp
        have hmember (i : Nat) (hi : i < l.length) : l[i]∈U := by
          rw [←hl]
          simp
        have hnotx (i : Nat) (hi : i < l.length) : l[i]≠x := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.2.1
        have hnoty (i : Nat) (hi : i < l.length) : l[i]≠y := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.1
        have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
          by_cases h : n < 2
          · omega
          · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
        obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · rfl
          · decide
          · have hj' : j < l.length := by omega
            have hh : C.Adj x l[j] := by simpa using hAdj
            exact (hnoty j hj' (hm x y l[j] hx hy (hu (hmember j hj')) hxy hh).symm).elim
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · decide
          · rfl
          · have hj' : j < l.length := by omega
            have hh : C.Adj y l[j] := by simpa using hAdj
            exact (hnotx j hj' (hm y x l[j] hy hx (hu (hmember j hj')) hxy.symm hh).symm).elim
        · have hi' : i < l.length := by omega
          obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · have hh : C.Adj x l[i] := by simpa using hAdj.symm
            exact (hnoty i hi' (hm x y l[i] hx hy (hu (hmember i hi')) hxy hh).symm).elim
          · have hh : C.Adj y l[i] := by simpa using hAdj.symm
            exact (hnotx i hi' (hm y x l[i] hy hx (hu (hmember i hi')) hxy.symm hh).symm).elim
          · have hj' : j < l.length := by omega
            have hh : C.Adj l[i] l[j] := by simpa using hAdj
            have he := hord i j hi' hj' hh
            omega
    · refine ⟨T.toList,T.nodup_toList,by simp,?_⟩
      intro i j hi hj ha
      exact (hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩).elim


theorem slot_inj (m : Fin 4) (t : Fin 5) : Function.Injective ((fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t) := by
  fin_cases m <;> fin_cases t <;> decide

theorem slot_mask (m : Fin 4) (t : Fin 5) (i j : Fin 12) (hne : i≠j)
    (h : (fun (t : Nat) (i j : Fin 12) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 11-t ∧ j.val < 11-t ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val ((fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t i) ((fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t j)) :
    ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val)=true := by
  have hh : ∀ (m : Fin 4) (t : Fin 5) (i j : Fin 12), i≠j →
    (fun (t : Nat) (i j : Fin 12) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 11-t ∧ j.val < 11-t ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val ((fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t i) ((fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t j) →
    ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val)=true := by decide
  exact hh m t i j hne h
theorem star_matching_isolates (m : Fin 4) (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))

    (hT : T.card=12) (x : Fin 23) (hx : x∈T)
    (I : Finset (Fin 23)) (hIs : I⊆T) (hxI : x∉I)
    (hIso : ∀ v∈I, ∀ z∈T, ¬C.Adj v z)
    (hm : ∀ a b c, a∈T → b∈T → c∈T → a≠x → C.Adj a b → C.Adj a c → b=c)
    (hd : (T.filter (C.Adj x)).card ≤ 4)
    (hIc : I.card=(T.filter (C.Adj x)).card) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  let U := T\I
  let L := U.filter (C.Adj x)
  let R := U.erase x \ L
  have hxU : x∈U := mem_sdiff.mpr ⟨hx,hxI⟩
  have hUs : U⊆T := sdiff_subset
  have hLeq : L=T.filter (C.Adj x) := by
    ext a
    constructor
    · intro h
      exact mem_filter.mpr ⟨hUs (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨ha,hxa⟩:=mem_filter.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun hI=>hIso a hI x hx hxa.symm⟩,hxa⟩
  have hL : L.card ≤ 4 := hLeq.symm ▸ hd
  have hIL : I.card=L.card := hIc.trans (congrArg card hLeq).symm
  have hU : U.card=12-L.card := by rw [card_sdiff_of_subset hIs,hT,hIL]
  have hLsub : L⊆U.erase x := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_filter.mp ha).2.ne.symm,(mem_filter.mp ha).1⟩
  have hR : R.card=11-2*L.card := by
    rw [card_sdiff_of_subset hLsub,card_erase_of_mem hxU,hU]
    omega
  have hRsub : R⊆U.erase x := sdiff_subset
  have hRT : R⊆T := hRsub.trans ((erase_subset _ _).trans hUs)
  have hLT : L⊆T := (filter_subset _ _).trans hUs
  have hxL : x∉L := by simp [L]
  have hxR : x∉R := fun h=>(mem_erase.mp (hRsub h)).1 rfl
  have hLR : ∀ a∈L,∀ b∈R,a≠b := by
    intro a ha b hb hab
    exact (mem_sdiff.mp hb).2 (hab ▸ ha)
  obtain ⟨r,hrnd,hr,hrord⟩:= pair_order C R
    (fun a b c ha hb hc hab hac => hm a b c (hRT ha) (hRT hb) (hRT hc)
      (fun h=>hxR (h ▸ ha)) hab hac)
  have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrnd,hr]
  have hrmem (a : Fin 23) : a∈r ↔ a∈R := by rw [←hr,List.mem_toFinset]
  let l0 := x::L.toList
  let l1 := l0++r
  let l := l1++I.toList
  have hLL : L.toList.length=L.card := by simp
  have hLL' : (x::L.toList).length=L.card+1 := by simp
  have hl0 : l0.length=L.card+1 := by simp [l0]
  have hl1 : l1.length=12-L.card := by simp only [l1,List.length_append,hl0,hrl,hR]; omega
  have hl : l.length=12 := by simp [l,hl1,hIL]; omega
  have h0R : ∀ a∈l0,∀ b∈r,a≠b := by
    intro a ha b hb
    simp only [l0,List.mem_cons,Finset.mem_toList] at ha
    rcases ha with rfl|ha
    · exact fun h=>hxR (h.symm ▸ (hrmem b).mp hb)
    · exact hLR a ha b ((hrmem b).mp hb)
  have hl0n : l0.Nodup := by simp [l0,hxL,L.nodup_toList]
  have hl1n : l1.Nodup := List.nodup_append.mpr ⟨hl0n,hrnd,h0R⟩
  have hdI : ∀ a∈l1,∀ b∈I.toList,a≠b := by
    intro a ha b hb he
    have haU : a∈U := by
      simp only [l1,l0,List.mem_append,List.mem_cons,Finset.mem_toList] at ha
      rcases ha with (rfl|ha)|ha
      · exact hxU
      · exact (mem_filter.mp ha).1
      · exact (mem_erase.mp (hRsub ((hrmem _).mp ha))).2
    exact (mem_sdiff.mp haU).2 (he.symm ▸ Finset.mem_toList.mp hb)
  have hln : l.Nodup := List.nodup_append.mpr ⟨hl1n,I.nodup_toList,hdI⟩
  have hlT (a : Fin 23) (ha : a∈l) : a∈T := by
    simp only [l,l1,l0,List.mem_append,List.mem_cons,Finset.mem_toList] at ha
    rcases ha with ((rfl|ha)|ha)|ha
    · exact hx
    · exact hLT ha
    · exact hRT ((hrmem a).mp ha)
    · exact hIs ha
  let g (i : Fin 12) : Fin 23 := l[i.val]'(by omega)
  have gT (i : Fin 12) : g i∈T := hlT _ (List.getElem_mem _)
  have gInj : Function.Injective g := fun i j he => Fin.ext (hln.getElem_inj_iff.mp he)
  have g0 (i : Fin 12) (h : i.val=0) : g i=x := by
    unfold g
    rw [List.getElem_append_left (show i.val < l1.length by omega),List.getElem_append_left (show i.val < l0.length by omega)]
    simp [l0,h]
  have gI (i : Fin 12) (h : l1.length ≤ i.val) : g i∈I := by
    unfold g
    rw [List.getElem_append_right h]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have gL (i : Fin 12) (h0 : 0 < i.val) (h : i.val ≤ L.card) : g i∈L := by
    unfold g
    rw [List.getElem_append_left (show i.val < l1.length by omega),List.getElem_append_left (show i.val < l0.length by omega)]
    change (x::L.toList)[i.val]'(by omega)∈L
    have hle : i.val-1 < L.toList.length := by simp; omega
    have hh := List.getElem_cons_succ x L.toList (i.val-1) (by simp; omega)
    have hidx : (x::L.toList)[i.val]'(by omega)=L.toList[i.val-1]'hle := by
      simpa only [Nat.sub_add_cancel h0] using hh
    rw [hidx]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have gR (i : Fin 12) (h0 : L.card < i.val) (h : i.val < l1.length) :
      g i=r[i.val-L.card-1]'(by omega) := by
    unfold g
    rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    congr 1
    omega
  have gRmem (i : Fin 12) (h0 : L.card < i.val) (h : i.val < l1.length) : g i∈R := by
    rw [gR i h0 h]
    exact (hrmem _).mp (List.getElem_mem _)
  have hxg (i : Fin 12) (h : i.val≠0) : g i≠x := by
    intro hh
    have he := gInj (hh.trans (g0 0 rfl).symm)
    exact h (congrArg Fin.val he)
  let t : Fin 5 := ⟨L.card,by omega⟩
  have sound (i j : Fin 12) (ha : C.Adj (g i) (g j)) : (fun (t : Nat) (i j : Fin 12) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 11-t ∧ j.val < 11-t ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val i j := by
    have hil : i.val < l1.length := by
      by_contra h
      exact hIso _ (gI i (by omega)) _ (gT _) ha
    have hjl : j.val < l1.length := by
      by_contra h
      exact hIso _ (gI j (by omega)) _ (gT _) ha.symm
    change (fun (t : Nat) (i j : Fin 12) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 11-t ∧ j.val < 11-t ∧ (i.val-t-1)/2=(j.val-t-1)/2)) L.card i j
    by_cases he : i.val=0
    · rw [g0 i he] at ha
      have hj0 : j.val≠0 := by intro h; exact ha.ne (g0 j h).symm
      by_cases h : j.val ≤ L.card
      · exact Or.inl ⟨he,by omega,h⟩
      · exact ((mem_sdiff.mp (gRmem j (by omega) hjl)).2
          (mem_filter.mpr ⟨(mem_erase.mp (hRsub (gRmem j (by omega) hjl))).2,ha⟩)).elim
    · by_cases hj : j.val=0
      · rw [g0 j hj] at ha
        by_cases h : i.val ≤ L.card
        · exact Or.inr (Or.inl ⟨hj,by omega,h⟩)
        · exact ((mem_sdiff.mp (gRmem i (by omega) hil)).2
            (mem_filter.mpr ⟨(mem_erase.mp (hRsub (gRmem i (by omega) hil))).2,ha.symm⟩)).elim
      · by_cases hli : i.val ≤ L.card
        · have had := (mem_filter.mp (gL i (by omega) hli)).2
          exact (hxg j hj (hm (g i) (g j) x (gT i) (gT j) hx (hxg i he) ha had.symm)).elim
        · by_cases hlj : j.val ≤ L.card
          · have had := (mem_filter.mp (gL j (by omega) hlj)).2
            exact (hxg i he (hm (g j) (g i) x (gT j) (gT i) hx (hxg j hj) ha.symm had.symm)).elim
          · have hne : i.val≠j.val := fun h=>ha.ne (congrArg g (Fin.ext h))
            rw [gR i (by omega) hil,gR j (by omega) hjl] at ha
            have hpair := hrord _ _ _ _ ha
            have hip : i.val < 11-L.card := by omega
            have hjp : j.val < 11-L.card := by omega
            exact Or.inr (Or.inr ⟨by omega,by omega,hip,hjp,hpair⟩)
  let f := g ∘ (fun (m : Fin 4) (t : Fin 5) => (![![![1,0,3,2,5,7,8,9,10,11,6,4],![0,1,2,3,4,6,7,8,9,10,5,11],![0,1,3,2,5,7,8,9,10,11,6,4],![0,1,4,2,6,3,8,9,10,11,7,5],![7,2,0,3,5,4,8,9,10,11,6,1]],
    ![![1,0,3,2,5,7,8,9,10,4,6,11],![0,1,2,10,4,6,7,8,9,3,5,11],![0,1,3,2,5,7,8,9,10,4,6,11],![1,0,2,8,3,4,5,6,7,9,10,11],![7,1,0,2,5,3,8,9,10,4,6,11]],
    ![![1,2,3,5,6,7,9,10,8,4,0,11],![0,1,2,4,5,6,8,9,7,3,10,11],![0,1,2,3,4,5,7,8,6,9,10,11],![0,1,2,8,3,4,6,7,5,9,10,11],![0,1,2,7,3,4,5,6,8,9,10,11]],
    ![![0,11,1,3,5,6,7,2,9,10,8,4],![0,1,2,4,6,7,8,3,10,11,9,5],![0,1,2,3,5,6,7,9,10,11,8,4],![0,1,2,4,3,8,6,9,10,11,7,5],![1,0,2,3,7,4,5,8,9,10,6,11]]] : Fin 4 → Fin 5 → Fin 12 → Fin 12) m t) m t
  have hf := gInj.comp (slot_inj m t)
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro i j h
  refine (compl_adj C _ _).mpr ⟨fun he=>h.1 (hf he),?_⟩
  intro he
  exact Bool.noConfusion (h.2.symm.trans (slot_mask m t i j h.1 (sound _ _ he)))

theorem no_branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a b c : Fin 23)
    (hn : ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
  by_contra h
  exact hn ⟨b,hb,c,hc,h,hab,hac⟩

theorem matching_twelve_with_isolate (m : Fin 4) (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (hT : T.card=12) (v : Fin 23) (hv : v∈T) (hi : ∀ u∈T, ¬C.Adj v u)
    (hm : ∀ a∈T, ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  have h0 : T.filter (C.Adj v)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hi z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  apply star_matching_isolates m C T hT v hv ∅ (empty_subset _) (by simp)
  · simp
  · intro a b c ha hb hc _ hab hac
    exact no_branch C T a b c (hm a ha) hb hc hab hac
  · simp [h0]
  · simp [h0]

theorem two_actual_branches (m : Fin 4) (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10)
    (x y : Fin 23) (hx : x∈T) (hy : y∈T) (hxy : x≠y)
    (hbx : (fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T x) (hby : (fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T y)
    (hother : ∀ a∈T, a≠x → a≠y → ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  let L (a b : Fin 23) := (T.erase b).filter (C.Adj a)
  have hmem (a b z : Fin 23) (h : z∈L a b) : z∈T ∧ z≠b ∧ C.Adj a z := by
    obtain ⟨h1,h2⟩:=mem_filter.mp h
    exact ⟨(mem_erase.mp h1).2,(mem_erase.mp h1).1,h2⟩
  have hnonempty (a b : Fin 23) (h : (fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : (L a b).Nonempty := by
    obtain ⟨u,hu,w,hw,huw,hau,haw⟩:=h
    by_cases h : u=b
    · exact ⟨w,mem_filter.mpr ⟨mem_erase.mpr ⟨fun hh=>huw (h.trans hh.symm),hw⟩,haw⟩⟩
    · exact ⟨u,mem_filter.mpr ⟨mem_erase.mpr ⟨h,hu⟩,hau⟩⟩
  have hdis : Disjoint (L x y) (L y x) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hzT,hzy,hxz⟩:=hmem x y z hz
    obtain ⟨_,hzx,hyz⟩:=hmem y x z hz'
    exact hxy (no_branch C T z x y (hother z hzT hzx hzy) hx hy hxz.symm hyz.symm)
  let W := (T.erase x).erase y
  have hW : W.card=11 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx,hT]
  have hWT : W⊆T := (erase_subset _ _).trans (erase_subset _ _)
  have hN (a : Fin 23) (ha : a∈L x y ∪ L y x) : a∈T ∧ a≠x ∧ a≠y := by
    rcases mem_union.mp ha with ha|ha
    · exact ⟨(hmem _ _ _ ha).1,(hmem _ _ _ ha).2.2.ne.symm,(hmem _ _ _ ha).2.1⟩
    · exact ⟨(hmem _ _ _ ha).1,(hmem _ _ _ ha).2.1,(hmem _ _ _ ha).2.2.ne.symm⟩
  have hLW : L x y ∪ L y x⊆W := by
    intro a ha
    obtain ⟨haT,hax,hay⟩:=hN a ha
    exact mem_erase.mpr ⟨hay,mem_erase.mpr ⟨hax,haT⟩⟩
  have hex : ∃ a∈W, ∃ b∈W,C.Adj a b := by
    by_contra h
    have hi : C.IsIndepSet (W : Set (Fin 23)) := by
      intro a ha b hb _ hab
      exact h ⟨a,ha,b,hb,hab⟩
    have hc:=hα W hi
    omega
  obtain ⟨a,ha,b,hb,hab⟩:=hex
  have hnonadj (a : Fin 23) (ha : a∈L x y ∪ L y x)
      (b : Fin 23) (hb : b∈W) : ¬ C.Adj a b := by
    intro had
    obtain ⟨haT,hax,hay⟩:=hN a ha
    have hbx : b≠x := (mem_erase.mp (mem_erase.mp hb).2).1
    have hby : b≠y := (mem_erase.mp hb).1
    rcases mem_union.mp ha with ha|ha
    · exact hbx (no_branch C T a b x (hother a haT hax hay) (hWT hb) hx had (hmem _ _ _ ha).2.2.symm)
    · exact hby (no_branch C T a b y (hother a haT hax hay) (hWT hb) hy had (hmem _ _ _ ha).2.2.symm)
  have hab' : {a,b}⊆W\(L x y ∪ L y x) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_sdiff.mpr ⟨ha,fun h=>hnonadj v h b hb hab⟩
    · exact mem_sdiff.mpr ⟨hb,fun h=>hnonadj v h a ha hab.symm⟩
  have hcard := card_le_card hab'
  rw [card_insert_of_notMem (by simp [hab.ne]),card_singleton,card_sdiff_of_subset hLW,hW,card_union_of_disjoint hdis] at hcard
  have hsum : (L x y).card+(L y x).card≤9 := by omega
  have step (a b : Fin 23) (ha : a∈T) (hb : b∈T) (hab : a≠b)
      (ho : ∀ z∈T,z≠a → z≠b → ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T z)
      (hl : (L a b).card≤4) (hsmall : (L a b).card≤(L b a).card) :
      (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
    let U := T.erase b
    have hU : U.card=12 := by simp [U,card_erase_of_mem hb,hT]
    have haU : a∈U := mem_erase.mpr ⟨hab,ha⟩
    obtain ⟨I,hIs,hIc⟩:=exists_subset_card_eq hsmall
    have hIU : I⊆U := by
      intro v hv
      obtain ⟨hvT,hva,hbv⟩:=hmem b a v (hIs hv)
      exact mem_erase.mpr ⟨hbv.ne.symm,hvT⟩
    apply star_matching_isolates m C U hU a haU I hIU
    · intro h
      exact (hmem b a a (hIs h)).2.1 rfl
    · intro v hv z hz hvz
      obtain ⟨hvT,hva,hbv⟩:=hmem b a v (hIs hv)
      have he := no_branch C T v z b (ho v hvT hva hbv.ne.symm)
        (erase_subset _ _ hz) hb hvz hbv.symm
      exact (mem_erase.mp hz).1 he
    · intro u z w hu hz hw hne huz huw
      exact no_branch C T u z w
        (ho u (erase_subset _ _ hu) hne (mem_erase.mp hu).1)
        (erase_subset _ _ hz) (erase_subset _ _ hw) huz huw
    · exact hl
    · exact hIc
  by_cases h : (L x y).card≤(L y x).card
  · exact step x y hx hy hxy hother (by omega) h
  · exact step y x hy hx hxy.symm
      (fun z hz hzy hzx=>hother z hz hzx hzy) (by omega) (by omega)

theorem at_most_two_branches (m : Fin 4) (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (hα : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10)
    (hB : (T.filter ((fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)).card≤2) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  let B := T.filter ((fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)
  by_cases he : B.Nonempty
  · obtain ⟨x,hxB⟩:=he
    have hxT := (mem_filter.mp hxB).1
    have hbx := (mem_filter.mp hxB).2
    by_cases he' : (B.erase x).Nonempty
    · obtain ⟨y,hyB⟩:=he'
      have hyx := (mem_erase.mp hyB).1
      have hy := (mem_erase.mp hyB).2
      have hyT := (mem_filter.mp hy).1
      have hby := (mem_filter.mp hy).2
      apply two_actual_branches m C T hT hα x y hxT hyT hyx.symm hbx hby
      intro z hz hzx hzy hbz
      have hsub : ({x,y,z} : Finset (Fin 23))⊆B := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact hxB
        · exact hy
        · exact mem_filter.mpr ⟨hz,hbz⟩
      have hcc : ({x,y,z} : Finset (Fin 23)).card=3 := by
        rw [card_insert_of_notMem (by simp [hyx.symm,hzx.symm]),card_insert_of_notMem (by simp [hzy.symm]),card_singleton]
      have h := card_le_card hsub
      change B.card≤2 at hB
      omega
    · have hE : (B.erase x)=∅ := not_nonempty_iff_eq_empty.mp he'
      let U := T.erase x
      have hU : U.card=12 := by simp [U,card_erase_of_mem hxT,hT]
      obtain ⟨v,hv,w,hw,hvw,hxv,hxw⟩:=hbx
      have hvU : v∈U := mem_erase.mpr ⟨hxv.ne.symm,hv⟩
      have hnone (a : Fin 23) (ha : a∈U) : ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a := by
        intro hba
        have hmem : a∈B.erase x := mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_filter.mpr ⟨(erase_subset _ _ ha),hba⟩⟩
        simp [hE] at hmem
      apply matching_twelve_with_isolate m C U hU v hvU
      · intro z hz hvz
        exact (mem_erase.mp hz).1 (no_branch C T v z x (hnone v hvU)
          (erase_subset _ _ hz) hxT hvz hxv.symm)
      · intro a ha hb
        obtain ⟨b,hb,c,hc,hbc,hab,hac⟩:=hb
        exact hnone a ha ⟨b,erase_subset _ _ hb,c,erase_subset _ _ hc,hbc,hab,hac⟩
  · have hE : B=∅ := not_nonempty_iff_eq_empty.mp he
    have hex : ∃ x∈T, ∃ v∈T, C.Adj x v := by
      by_contra h
      have hi : C.IsIndepSet (T : Set (Fin 23)) := by
        intro a ha b hb _ hab
        exact h ⟨a,ha,b,hb,hab⟩
      have hc:=hα T hi
      omega
    obtain ⟨x,hx,v,hv,hxv⟩:=hex
    let U := T.erase x
    have hU : U.card=12 := by simp [U,card_erase_of_mem hx,hT]
    have hvU : v∈U := mem_erase.mpr ⟨hxv.ne.symm,hv⟩
    have hnone (a : Fin 23) (ha : a∈T) : ¬(fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a := by
      intro hba
      have hmem : a∈B := mem_filter.mpr ⟨ha,hba⟩
      simp [hE] at hmem
    apply matching_twelve_with_isolate m C U hU v hvU
    · intro z hz hvz
      exact (mem_erase.mp hz).1 (no_branch C T v z x (hnone v hv)
        (erase_subset _ _ hz) hx hvz hxv.symm)
    · intro a ha hb
      obtain ⟨b,hb,c,hc,hbc,hab,hac⟩:=hb
      exact hnone a (erase_subset _ _ ha) ⟨b,erase_subset _ _ hb,c,erase_subset _ _ hc,hbc,hab,hac⟩



theorem branch_count_eq (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) :
    T.filter ((fun (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)=T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
  classical
  ext a
  simp only [mem_filter,and_congr_right_iff]
  intro ha
  constructor
  · rintro ⟨b,hb,c,hc,hbc,hab,hac⟩
    have hs : ({b,c} : Finset (Fin 23))⊆T.filter (C.Adj a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hb,hab⟩
      · exact mem_filter.mpr ⟨hc,hac⟩
    have h := card_le_card hs
    rw [card_insert_of_notMem (by simp [hbc]),card_singleton] at h
    exact h
  · intro h
    obtain ⟨b,hb,c,hc,hbc⟩:=Finset.one_lt_card.mp (by omega : 1<(T.filter (C.Adj a)).card)
    exact ⟨b,(mem_filter.mp hb).1,c,(mem_filter.mp hc).1,hbc,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩


/-- Minimum branch count three over all independent ten-sets. -/
def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →
    (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∀ x y : Fin 23, x∉S → y∉S → x≠y →
        ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨
          ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨
          (¬C.Adj x y ∧
           ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =
              (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧
             max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨
            ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧
              3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →
    (∀ S : Finset (Fin 23), S.card=10 → C.IsIndepSet (S : Set (Fin 23)) →
      let T := (univ : Finset (Fin 23)) \ S
      3≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=3)) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

/-- Every independent ten-set leaves at least four exterior branches. -/
def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →
    (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∀ x y : Fin 23, x∉S → y∉S → x≠y →
        ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨
          ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨
          (¬C.Adj x y ∧
           ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =
              (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧
             max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨
            ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧
              3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →
    (∀ S : Finset (Fin 23), S.card=10 → C.IsIndepSet (S : Set (Fin 23)) →
      let T := (univ : Finset (Fin 23)) \ S
      4≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1.H2 := by
  classical
  intro h1 h2 m C ht ha he
  by_cases hsmall : ∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)≤2)
  · obtain ⟨S,hS,hI,hb⟩:=hsmall
    let T := (univ : Finset (Fin 23)) \ S
    have hT : T.card=13 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    apply at_most_two_branches m C T hT ha
    rw [branch_count_eq]
    exact hb
  have hmin (S : Finset (Fin 23)) (hS : S.card=10) (hi : C.IsIndepSet (S : Set (Fin 23))) :
      let T := (univ : Finset (Fin 23)) \ S
      3≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card) := by
    dsimp
    by_contra h
    apply hsmall
    refine ⟨S,hS,hi,?_⟩
    dsimp
    omega
  by_cases hthree : ∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      (let T := (univ : Finset (Fin 23)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=3)
  · exact h1 m C ht ha he hmin hthree
  · apply h2 m C ht ha he
    intro S hS hi
    have h := hmin S hS hi
    dsimp at h ⊢
    by_contra hh
    exact hthree ⟨S,hS,hi,by dsimp; omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1
