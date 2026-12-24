import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
-- Order the exterior matching in consecutive pairs and use the five missing edges.

open Finset SimpleGraph
open scoped Classical
namespace ExteriorMatchingSimple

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

end ExteriorMatchingSimple

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro C ht hd ha hex hatt hneq hm hno hn
  obtain ⟨S,hS,hi⟩ := hex
  exact ExteriorMatchingSimple.exterior_matching_embeds C S hS (fun x y z hx hy hz hxy hxz =>
    hm S x y z hS hi hx hy hz hxy hxz)

