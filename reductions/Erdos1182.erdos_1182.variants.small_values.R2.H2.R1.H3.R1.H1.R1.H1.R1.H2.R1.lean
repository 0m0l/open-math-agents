import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Pruning by the number of branching vertices in the exterior of an independent nine-set.
Reuse the previously verified elementary matching order and extend it to stars of up to four leaves.
All five embeddings of the star-plus-matching models are checked by finite kernel reduction. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
/-- A finite graph of maximum degree one can be listed in consecutive pairs,
with its isolated vertices following the pairs. -/
theorem pair_order (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
    ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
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
        have hmember (i : Nat) (hi : i<l.length) : l[i]∈U := by
          rw [←hl]
          simp
        have hnotx (i : Nat) (hi : i<l.length) : l[i]≠x := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.2.1
        have hnoty (i : Nat) (hi : i<l.length) : l[i]≠y := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.1
        have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
          by_cases h : n<2
          · omega
          · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
        obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · rfl
          · decide
          · have hj' : j<l.length := by omega
            have hh : C.Adj x l[j] := by simpa using hAdj
            exact (hnoty j hj' (hm x y l[j] hx hy (hu (hmember j hj')) hxy hh).symm).elim
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · decide
          · rfl
          · have hj' : j<l.length := by omega
            have hh : C.Adj y l[j] := by simpa using hAdj
            exact (hnotx j hj' (hm y x l[j] hy hx (hu (hmember j hj')) hxy.symm hh).symm).elim
        · have hi' : i<l.length := by omega
          obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · have hh : C.Adj x l[i] := by simpa using hAdj.symm
            exact (hnoty i hi' (hm x y l[i] hx hy (hu (hmember i hi')) hxy hh).symm).elim
          · have hh : C.Adj y l[i] := by simpa using hAdj.symm
            exact (hnotx i hi' (hm y x l[i] hy hx (hu (hmember i hi')) hxy.symm hh).symm).elim
          · have hj' : j<l.length := by omega
            have hh : C.Adj l[i] l[j] := by simpa using hAdj
            have he := hord i j hi' hj' hh
            omega
    · refine ⟨T.toList,T.nodup_toList,by simp,?_⟩
      intro i j hi hj ha
      exact (hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩).elim

theorem exterior_matching_embeds (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hS : S.card=10)
    (hm : ∀ x y z, x∉S → y∉S → z∉S → C.Adj x y → C.Adj x z → y=z) :
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  classical
  let T := (Finset.univ : Finset (Fin 21)) \ S
  have hT : T.card=11 := by simp [T,Finset.card_sdiff_of_subset (Finset.subset_univ S),hS]
  obtain ⟨l,hn,hl,hord⟩ := pair_order C T (fun x y z hx hy hz hxy hxz=>
    hm x y z (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2 hxy hxz)
  have hlen : l.length=11 := by rw [←List.toFinset_card_of_nodup hn,hl,hT]
  let f (i : Fin 11) := l[i.val]'(by omega)
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hn.getElem_inj_iff.mp h
  have hmask : ∀ i j : Fin 11, i≠j → i.val/2=j.val/2 →
      (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val)=true := by decide
  intro G
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro i j ha
  apply (compl_adj C _ _).mpr
  refine ⟨fun he=>ha.1 (hinj he),?_⟩
  intro hh
  have h := hord i.val j.val (by omega) (by omega) hh
  exact Bool.noConfusion (ha.2.symm.trans (hmask i j ha.1 h))

theorem slot_inj (t : Fin 5) : Function.Injective ((fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t) := by
  fin_cases t <;> decide

theorem slot_mask (t : Fin 5) (i j : Fin 11) (hne : i≠j)
    (h : (fun (t : Nat) (i j : Fin 11) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 10 ∧ j.val < 10 ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val ((fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t i) ((fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t j)) :
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)=true := by
  have hh : ∀ t : Fin 5, ∀ i j : Fin 11, i≠j →
    (fun (t : Nat) (i j : Fin 11) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 10 ∧ j.val < 10 ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val ((fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t i) ((fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t j) →
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)=true := by decide
  exact hh t i j hne h

theorem star_matching_with_isolate (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (hT : T.card=11) (x v : Fin 21) (hx : x∈T) (hv : v∈T) (hxv : x≠v)
    (hi : ∀ z∈T, ¬ C.Adj v z)
    (hm : ∀ a b c, a∈T → b∈T → c∈T → a≠x → C.Adj a b → C.Adj a c → b=c)
    (hd : (T.filter (C.Adj x)).card ≤ 4) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let U := T.erase v
  let L := U.filter (C.Adj x)
  let R := U.erase x \ L
  have hxU : x∈U := mem_erase.mpr ⟨hxv,hx⟩
  have hU : U.card=10 := by simp [U,card_erase_of_mem hv,hT]
  have hLsub : L⊆U.erase x := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_filter.mp ha).2.ne.symm,(mem_filter.mp ha).1⟩
  have hL : L.card ≤ 4 := (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hd
  have hR : R.card=9-L.card := by
    rw [card_sdiff_of_subset hLsub,card_erase_of_mem hxU,hU]
  have hRsub : R⊆U.erase x := sdiff_subset
  have hRT : R⊆T := hRsub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hLT : L⊆T := (filter_subset _ _).trans (erase_subset _ _)
  have hxL : x∉L := by simp [L]
  have hxR : x∉R := fun h=>(mem_erase.mp (hRsub h)).1 rfl
  have hvL : v∉L := fun h=>(mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hvR : v∉R := fun h=>(mem_erase.mp (mem_erase.mp (hRsub h)).2).1 rfl
  have hLR : ∀ a∈L,∀ b∈R,a≠b := by
    intro a ha b hb hab
    exact (mem_sdiff.mp hb).2 (hab ▸ ha)
  obtain ⟨r,hrnd,hr,hrord⟩:= pair_order C R
    (fun a b c ha hb hc hab hac => hm a b c (hRT ha) (hRT hb) (hRT hc)
      (fun h=>hxR (h ▸ ha)) hab hac)
  have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrnd,hr]
  have hrmem (a : Fin 21) : a∈r ↔ a∈R := by rw [←hr,List.mem_toFinset]
  let l0 := x::L.toList
  let l1 := l0++r
  let l := l1++[v]
  have hLL : L.toList.length=L.card := by simp
  have hLL' : (x::L.toList).length=L.card+1 := by simp
  have hl0 : l0.length=L.card+1 := by simp [l0]
  have hl1 : l1.length=10 := by simp only [l1,List.length_append,hl0,hrl,hR]; omega
  have hl : l.length=11 := by simp [l,hl1]
  have h0R : ∀ a∈l0,∀ b∈r,a≠b := by
    intro a ha b hb
    simp only [l0,List.mem_cons,Finset.mem_toList] at ha
    rcases ha with rfl|ha
    · exact fun h=>hxR (h.symm ▸ (hrmem b).mp hb)
    · exact hLR a ha b ((hrmem b).mp hb)
  have hl0n : l0.Nodup := by simp [l0,hxL,L.nodup_toList]
  have hl1n : l1.Nodup := List.nodup_append.mpr ⟨hl0n,hrnd,h0R⟩
  have hv1 : v∉l1 := by simp [l1,l0,hxv.symm,hvL,hrmem,hvR]
  have hln : l.Nodup := by simp [l,List.nodup_append,hl1n]; exact fun a ha he=>hv1 (he ▸ ha)
  have hlT (a : Fin 21) (ha : a∈l) : a∈T := by
    simp only [l,l1,l0,List.mem_append,List.mem_cons,Finset.mem_toList,List.not_mem_nil,or_false] at ha
    rcases ha with ((rfl|ha)|ha)|rfl
    · exact hx
    · exact hLT ha
    · exact hRT ((hrmem a).mp ha)
    · exact hv
  let g (i : Fin 11) : Fin 21 := l[i.val]'(by omega)
  have gT (i : Fin 11) : g i∈T := hlT _ (List.getElem_mem _)
  have gInj : Function.Injective g := fun i j he => Fin.ext (hln.getElem_inj_iff.mp he)
  have g0 (i : Fin 11) (h : i.val=0) : g i=x := by
    unfold g
    rw [List.getElem_append_left (show i.val<l1.length by omega),List.getElem_append_left (show i.val<l0.length by omega)]
    simp [l0,h]
  have gV (i : Fin 11) (h : i.val=10) : g i=v := by
    unfold g
    rw [List.getElem_append_right (by omega)]
    have he : i.val-l1.length=0 := by omega
    simp [he]
  have gL (i : Fin 11) (h0 : 0 < i.val) (h : i.val ≤ L.card) : g i∈L := by
    unfold g
    rw [List.getElem_append_left (show i.val<l1.length by omega),List.getElem_append_left (show i.val<l0.length by omega)]
    change (x::L.toList)[i.val]'(by omega)∈L
    have hle : i.val-1 < L.toList.length := by simp; omega
    have hh := List.getElem_cons_succ x L.toList (i.val-1) (by simp; omega)
    have hidx : (x::L.toList)[i.val]'(by omega)=L.toList[i.val-1]'hle := by
      simpa only [Nat.sub_add_cancel h0] using hh
    rw [hidx]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have gR (i : Fin 11) (h0 : L.card < i.val) (h : i.val < 10) :
      g i=r[i.val-L.card-1]'(by omega) := by
    unfold g
    rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    congr 1
    omega
  have gRmem (i : Fin 11) (h0 : L.card < i.val) (h : i.val < 10) : g i∈R := by
    rw [gR i h0 h]
    exact (hrmem _).mp (List.getElem_mem _)
  have hxg (i : Fin 11) (h : i.val≠0) : g i≠x := by
    intro hh
    have he := gInj (hh.trans (g0 0 rfl).symm)
    exact h (congrArg Fin.val he)
  let t : Fin 5 := ⟨L.card,by omega⟩
  have sound (i j : Fin 11) (ha : C.Adj (g i) (g j)) : (fun (t : Nat) (i j : Fin 11) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 10 ∧ j.val < 10 ∧ (i.val-t-1)/2=(j.val-t-1)/2)) t.val i j := by
    have hil : i.val < 10 := by
      by_contra h
      rw [gV i (by omega)] at ha
      exact hi _ (gT _) ha
    have hjl : j.val < 10 := by
      by_contra h
      rw [gV j (by omega)] at ha
      exact hi _ (gT _) ha.symm
    change (fun (t : Nat) (i j : Fin 11) => (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ t) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ t) ∨ (t < i.val ∧ t < j.val ∧ i.val < 10 ∧ j.val < 10 ∧ (i.val-t-1)/2=(j.val-t-1)/2)) L.card i j
    change (i.val=0 ∧ 1 ≤ j.val ∧ j.val ≤ L.card) ∨ (j.val=0 ∧ 1 ≤ i.val ∧ i.val ≤ L.card) ∨ _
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
          · rw [gR i (by omega) hil,gR j (by omega) hjl] at ha
            exact Or.inr (Or.inr ⟨by omega,by omega,hil,hjl,hrord _ _ _ _ ha⟩)
  let f := g ∘ (fun t : Fin 5 => (![![0,9,1,2,3,4,5,6,7,8,10],
    ![0,1,2,3,4,5,6,7,8,9,10],
    ![0,1,9,2,3,4,5,6,7,8,10],
    ![1,0,2,4,3,6,7,5,8,9,10],
    ![1,0,2,9,3,5,6,4,7,8,10]] : Fin 5 → Fin 11 → Fin 11) t) t
  have hf := gInj.comp (slot_inj t)
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro i j h
  refine (compl_adj C _ _).mpr ⟨fun he=>h.1 (hf he),?_⟩
  intro he
  exact Bool.noConfusion (h.2.symm.trans (slot_mask t i j h.1 (sound _ _ he)))

theorem no_branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
    (hn : ¬(fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
  by_contra h
  exact hn ⟨b,hb,c,hc,h,hab,hac⟩

theorem matching_eleven (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=11)
    (hm : ∀ a∈T, ¬(fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let S := (univ : Finset (Fin 21)) \ T
  have hS : S.card=10 := by simp [S,card_sdiff_of_subset (subset_univ _),hT]
  exact exterior_matching_embeds C S hS (by
    intro a b c ha hb hc hab hac
    have hmem (a : Fin 21) (ha : a∉S) : a∈T := by simpa [S] using ha
    exact no_branch C T a b c (hm a (hmem a ha)) (hmem b hb) (hmem c hc) hab hac)

theorem two_actual_branches (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (x y : Fin 21) (hx : x∈T) (hy : y∈T) (hxy : x≠y)
    (hbx : (fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T x) (hby : (fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T y)
    (hother : ∀ a∈T, a≠x → a≠y → ¬(fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let L (a b : Fin 21) := (T.erase b).filter (C.Adj a)
  have hmem (a b z : Fin 21) (h : z∈L a b) : z∈T ∧ z≠b ∧ C.Adj a z := by
    obtain ⟨h1,h2⟩:=mem_filter.mp h
    exact ⟨(mem_erase.mp h1).2,(mem_erase.mp h1).1,h2⟩
  have hnonempty (a b : Fin 21) (h : (fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T a) : (L a b).Nonempty := by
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
  have hLI : C.IsIndepSet ((L x y ∪ L y x : Finset (Fin 21)) : Set (Fin 21)) := by
    intro u hu w hw hne hadj
    have hN : ∀ a∈L x y ∪ L y x, a∈T ∧ a≠x ∧ a≠y := by
      intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact ⟨(hmem _ _ _ ha).1,(hmem _ _ _ ha).2.2.ne.symm,(hmem _ _ _ ha).2.1⟩
      · exact ⟨(hmem _ _ _ ha).1,(hmem _ _ _ ha).2.1,(hmem _ _ _ ha).2.2.ne.symm⟩
    obtain ⟨huT,hux,huy⟩:=hN u hu
    obtain ⟨hwT,hwx,hwy⟩:=hN w hw
    rcases mem_union.mp hu with hu|hu
    · exact hwx (no_branch C T u w x (hother u huT hux huy) hwT hx hadj (hmem _ _ _ hu).2.2.symm)
    · exact hwy (no_branch C T u w y (hother u huT hux huy) hwT hy hadj (hmem _ _ _ hu).2.2.symm)
  have hsum : (L x y).card+(L y x).card≤9 := by
    rw [←card_union_of_disjoint hdis]
    exact hα _ hLI
  have step (a b : Fin 21) (ha : a∈T) (hb : b∈T) (hab : a≠b)
      (hba : (fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T b)
      (ho : ∀ z∈T,z≠a → z≠b → ¬(fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T z)
      (hl : (L a b).card≤4) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
    obtain ⟨v,hv⟩:=hnonempty b a hba
    obtain ⟨hvT,hva,hbv⟩:=hmem b a v hv
    let U := T.erase b
    have hU : U.card=11 := by simp [U,card_erase_of_mem hb,hT]
    have haU : a∈U := mem_erase.mpr ⟨hab,ha⟩
    have hvU : v∈U := mem_erase.mpr ⟨hbv.ne.symm,hvT⟩
    apply star_matching_with_isolate C U hU a v haU hvU hva.symm
    · intro z hz hvz
      have he := no_branch C T v z b (ho v hvT hva hbv.ne.symm)
        (erase_subset _ _ hz) hb hvz hbv.symm
      exact (mem_erase.mp hz).1 he
    · intro u z w hu hz hw hne huz huw
      exact no_branch C T u z w
        (ho u (erase_subset _ _ hu) hne (mem_erase.mp hu).1)
        (erase_subset _ _ hz) (erase_subset _ _ hw) huz huw
    · exact hl
  by_cases h : (L x y).card≤4
  · exact step x y hx hy hxy hby hother h
  · exact step y x hy hx hxy.symm hbx
      (fun z hz hzy hzx=>hother z hz hzx hzy) (by omega)

theorem at_most_two_branches (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hB : (T.filter ((fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)).card≤2) : ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  classical
  let B := T.filter ((fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)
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
      apply two_actual_branches C T hT hα x y hxT hyT hyx.symm hbx hby
      intro z hz hzx hzy hbz
      have hsub : ({x,y,z} : Finset (Fin 21))⊆B := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact hxB
        · exact hy
        · exact mem_filter.mpr ⟨hz,hbz⟩
      have hcc : ({x,y,z} : Finset (Fin 21)).card=3 := by
        rw [card_insert_of_notMem (by simp [hyx.symm,hzx.symm]),card_insert_of_notMem (by simp [hzy.symm]),card_singleton]
      have h := card_le_card hsub
      change B.card≤2 at hB
      omega
    · have hE : (B.erase x)=∅ := not_nonempty_iff_eq_empty.mp he'
      let U := T.erase x
      have hU : U.card=11 := by simp [U,card_erase_of_mem hxT,hT]
      apply matching_eleven C U hU
      intro a ha hb
      obtain ⟨b,hb,c,hc,hbc,hab,hac⟩:=hb
      have hba : a∈B := mem_filter.mpr ⟨erase_subset _ _ ha,b,erase_subset _ _ hb,c,erase_subset _ _ hc,hbc,hab,hac⟩
      have hmem : a∈B.erase x := mem_erase.mpr ⟨(mem_erase.mp ha).1,hba⟩
      simp [hE] at hmem
  · have hE : B=∅ := not_nonempty_iff_eq_empty.mp he
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0<T.card)
    let U := T.erase x
    have hU : U.card=11 := by simp [U,card_erase_of_mem hx,hT]
    apply matching_eleven C U hU
    intro a ha hb
    obtain ⟨b,hb,c,hc,hbc,hab,hac⟩:=hb
    have hba : a∈B := mem_filter.mpr ⟨erase_subset _ _ ha,b,erase_subset _ _ hb,c,erase_subset _ _ hc,hbc,hab,hac⟩
    simp [hE] at hba


theorem branch_count_eq (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) :
    T.filter ((fun (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) => ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c) C T)=T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
  classical
  ext a
  simp only [mem_filter,and_congr_right_iff]
  intro ha
  constructor
  · rintro ⟨b,hb,c,hc,hbc,hab,hac⟩
    have hs : ({b,c} : Finset (Fin 21))⊆T.filter (C.Adj a) := by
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

/-- Exterior minimum branch count exactly three. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∃ v, 6≤(univ.filter (C.Adj v)).card) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      let T := (univ : Finset (Fin 21)) \ S
      3≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=3)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

/-- Every independent nine-set leaves at least four exterior branches. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∃ v, 6≤(univ.filter (C.Adj v)).card) →
    (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))) →
    (∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      let T := (univ : Finset (Fin 21)) \ S
      4≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha he hdeg hgate
  by_cases hsmall : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)≤2)
  · obtain ⟨S,hS,hI,hb⟩:=hsmall
    let T := (univ : Finset (Fin 21)) \ S
    have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    apply at_most_two_branches C T hT ha
    rw [branch_count_eq]
    exact hb
  have hmin (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21))) :
      let T := (univ : Finset (Fin 21)) \ S
      3≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card) := by
    dsimp
    by_contra h
    apply hsmall
    refine ⟨S,hS,hi,?_⟩
    dsimp
    omega
  by_cases hthree : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=3)
  · exact h1 C ht hd ha he hdeg hgate hmin hthree
  · apply h2 C ht hd ha he hdeg hgate
    intro S hS hi
    have h := hmin S hS hi
    dsimp at h ⊢
    by_contra hh
    exact hthree ⟨S,hS,hi,by dsimp; omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
