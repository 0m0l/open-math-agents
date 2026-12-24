import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @kumagi
-- Two-attachment finite certificates and degree-five double-count pruning.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem full_attachment_gate (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
    (hgate : let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4)))) :
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  classical
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let cats (a b d : Nat) : List Nat :=
    List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (9-a-b-d) 0
  let adjB (a b d : Nat) (adj : Bool) (i j : Nat) : Bool :=
    if i<9 then
      if j<9 then false else ((cats a b d)[i]!).testBit (j-9)
    else if j<9 then ((cats a b d)[j]!).testBit (i-9)
    else (decide (i≠j)) && adj
  let valid (a b d : Nat) (adj : Bool) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup &&
    f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
       !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
         !adjB a b d adj f[i]! f[j]!))
  let tag (p q : Bool) : Nat := (if p then 1 else 0)+(if q then 2 else 0)
  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  let cert : Nat → Nat → Nat → Bool → List Nat := fun a b d e => match a,b,d,e with
    | 0, 0, 0, false => [9, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    | 0, 0, 0, true => [9, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    | 0, 0, 1, false => [9, 8, 10, 0, 7, 6, 5, 4, 3, 2, 1]
    | 0, 0, 2, false => [9, 1, 10, 0, 8, 7, 6, 5, 4, 3, 2]
    | 0, 0, 3, false => [8, 9, 2, 10, 1, 7, 6, 0, 5, 4, 3]
    | 0, 0, 4, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 0, 1, 0, false => [9, 10, 8, 7, 6, 5, 4, 0, 3, 2, 1]
    | 0, 1, 0, true => [9, 10, 8, 7, 6, 5, 4, 0, 3, 2, 1]
    | 0, 1, 1, false => [9, 1, 10, 0, 8, 7, 6, 5, 4, 3, 2]
    | 0, 1, 2, false => [9, 2, 8, 1, 10, 0, 7, 6, 5, 4, 3]
    | 0, 1, 3, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 0, 2, 0, false => [9, 10, 8, 7, 1, 6, 5, 0, 4, 3, 2]
    | 0, 2, 0, true => [9, 10, 8, 7, 1, 6, 5, 0, 4, 3, 2]
    | 0, 2, 1, false => [9, 2, 8, 1, 10, 0, 7, 6, 5, 4, 3]
    | 0, 2, 2, false => [9, 3, 8, 2, 7, 6, 1, 10, 0, 5, 4]
    | 0, 3, 0, false => [9, 10, 2, 8, 1, 7, 6, 0, 5, 4, 3]
    | 0, 3, 0, true => [9, 10, 2, 8, 1, 7, 6, 0, 5, 4, 3]
    | 0, 3, 1, false => [9, 3, 8, 2, 7, 6, 1, 10, 0, 5, 4]
    | 0, 4, 0, false => [9, 3, 8, 2, 7, 6, 1, 10, 0, 5, 4]
    | 1, 0, 0, false => [9, 10, 8, 0, 7, 6, 5, 4, 3, 2, 1]
    | 1, 0, 0, true => [9, 10, 8, 0, 7, 6, 5, 4, 3, 2, 1]
    | 1, 0, 1, false => [9, 1, 10, 0, 8, 7, 6, 5, 4, 3, 2]
    | 1, 0, 2, false => [8, 9, 2, 10, 1, 7, 6, 0, 5, 4, 3]
    | 1, 0, 3, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 1, 1, 0, false => [9, 10, 8, 0, 7, 6, 5, 1, 4, 3, 2]
    | 1, 1, 0, true => [9, 10, 8, 0, 7, 6, 5, 1, 4, 3, 2]
    | 1, 1, 1, false => [9, 2, 8, 0, 10, 1, 7, 6, 5, 4, 3]
    | 1, 1, 2, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 1, 2, 0, false => [9, 10, 8, 0, 2, 7, 6, 1, 5, 4, 3]
    | 1, 2, 0, true => [9, 10, 8, 0, 2, 7, 6, 1, 5, 4, 3]
    | 1, 2, 1, false => [9, 3, 8, 0, 7, 6, 2, 10, 1, 5, 4]
    | 1, 2, 2, false => [8, 4, 7, 3, 9, 0, 2, 10, 1, 6, 5]
    | 1, 3, 0, false => [9, 10, 3, 0, 2, 8, 7, 1, 6, 5, 4]
    | 1, 3, 0, true => [9, 10, 3, 0, 2, 8, 7, 1, 6, 5, 4]
    | 1, 3, 1, false => [8, 4, 7, 3, 9, 0, 2, 10, 1, 6, 5]
    | 1, 4, 0, false => [8, 4, 7, 3, 9, 0, 2, 10, 1, 6, 5]
    | 2, 0, 0, false => [9, 1, 10, 0, 8, 7, 6, 5, 4, 3, 2]
    | 2, 0, 0, true => [10, 9, 8, 7, 1, 6, 5, 0, 4, 3, 2]
    | 2, 0, 1, false => [8, 9, 2, 10, 1, 7, 6, 0, 5, 4, 3]
    | 2, 0, 2, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 2, 1, 0, false => [9, 1, 8, 0, 10, 2, 7, 6, 5, 4, 3]
    | 2, 1, 0, true => [10, 9, 8, 2, 1, 7, 6, 0, 5, 4, 3]
    | 2, 1, 1, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 2, 1, 2, false => [8, 4, 7, 3, 10, 2, 1, 9, 0, 6, 5]
    | 2, 2, 0, false => [9, 1, 8, 0, 7, 10, 3, 6, 2, 5, 4]
    | 2, 2, 0, true => [8, 9, 1, 3, 10, 2, 7, 0, 6, 5, 4]
    | 2, 2, 1, false => [8, 9, 1, 7, 4, 10, 3, 0, 2, 6, 5]
    | 2, 3, 0, false => [9, 1, 8, 0, 4, 10, 3, 7, 2, 6, 5]
    | 2, 3, 0, true => [8, 9, 1, 4, 0, 7, 3, 10, 2, 6, 5]
    | 2, 3, 1, false => [2, 10, 4, 8, 5, 9, 1, 3, 0, 7, 6]
    | 2, 4, 0, false => [5, 10, 4, 8, 3, 9, 1, 2, 0, 7, 6]
    | 3, 0, 0, false => [10, 9, 2, 8, 1, 7, 6, 0, 5, 4, 3]
    | 3, 0, 0, true => [10, 9, 2, 8, 1, 7, 6, 0, 5, 4, 3]
    | 3, 0, 1, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 3, 1, 0, false => [10, 9, 2, 3, 1, 8, 7, 0, 6, 5, 4]
    | 3, 1, 0, true => [10, 9, 2, 3, 1, 8, 7, 0, 6, 5, 4]
    | 3, 1, 1, false => [0, 9, 2, 8, 4, 10, 7, 1, 3, 6, 5]
    | 3, 2, 0, false => [2, 9, 1, 4, 10, 3, 8, 0, 7, 6, 5]
    | 3, 2, 0, true => [2, 9, 1, 4, 10, 3, 8, 0, 7, 6, 5]
    | 3, 2, 1, false => [0, 9, 2, 8, 5, 10, 4, 1, 3, 7, 6]
    | 3, 3, 0, false => [0, 9, 2, 8, 5, 10, 4, 1, 3, 7, 6]
    | 3, 3, 0, true => [2, 9, 1, 5, 0, 8, 4, 10, 3, 7, 6]
    | 4, 0, 0, false => [3, 9, 2, 10, 1, 8, 7, 0, 6, 5, 4]
    | 4, 1, 0, false => [3, 9, 2, 8, 1, 10, 7, 0, 4, 6, 5]
    | 4, 2, 0, false => [3, 9, 2, 8, 1, 10, 5, 0, 4, 7, 6]
    | _, _, _, _ => []
  letI : ∀ x y d e, Decidable (gate x y d e) := by intro x y d e; unfold gate; infer_instance
  have tagged_partition (l : List (Fin 21)) (p q : Fin 21→Bool) :
      ((l.filter (fun u=>p u && !q u)) ++ (l.filter (fun u=>!p u && q u)) ++
        (l.filter (fun u=>p u && q u)) ++ (l.filter (fun u=>!p u && !q u))).Perm l := by
    induction l with
    | nil => simp
    | cons u l ih =>
      let A := l.filter (fun u=>p u && !q u)
      let B := l.filter (fun u=>!p u && q u)
      let D := l.filter (fun u=>p u && q u)
      let E := l.filter (fun u=>!p u && !q u)
      have hi : (A++B++D++E).Perm l := ih
      cases hp : p u <;> cases hq : q u
      · have h := (List.perm_middle (a:=u) (l₁:=A++B++D) (l₂:=E)).trans (List.Perm.cons u hi)
        simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using h
      · have hmid := List.perm_middle (a:=u) (l₁:=A) (l₂:=B++D++E)
        have hh : (u::(A++(B++D++E))).Perm (u::l) := by simpa [List.append_assoc] using List.Perm.cons u hi
        simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using hmid.trans hh
      · simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using List.Perm.cons u hi
      · have hmid := List.perm_middle (a:=u) (l₁:=A++B) (l₂:=D++E)
        have hh : (u::((A++B)++(D++E))).Perm (u::l) := by simpa [List.append_assoc] using List.Perm.cons u hi
        simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using hmid.trans hh
  have map_constant_filter (l : List (Fin 21)) (p : Fin 21→Bool) (t : Fin 21→Nat) (n : Nat)
      (h : ∀ x, p x=true → t x=n) :
      (l.filter p).map t=List.replicate (l.filter p).length n := by
    induction l with
    | nil => simp
    | cons x l ih =>
      cases hx : p x
      · simp [hx,ih]
      · simp [hx,ih,h x hx,List.replicate_succ]
  have tag_bit0 (p q : Bool) : (tag p q).testBit 0=p := by cases p <;> cases q <;> decide
  have tag_bit1 (p q : Bool) : (tag p q).testBit 1=q := by cases p <;> cases q <;> decide
  have ordered_tags (l : List (Fin 21)) (p q : Fin 21→Bool) (hl : l.length=9) :
      let A := l.filter (fun u=>p u && !q u)
      let B := l.filter (fun u=>!p u && q u)
      let D := l.filter (fun u=>p u && q u)
      let E := l.filter (fun u=>!p u && !q u)
      (A++B++D++E).map (fun u=>tag (p u) (q u))=cats A.length B.length D.length := by
    dsimp
    have hperm := tagged_partition l p q
    have hh := hperm.length_eq
    simp only [List.length_append,hl] at hh
    unfold cats
    simp only [List.map_append]
    rw [map_constant_filter l _ _ 1, map_constant_filter l _ _ 2,
        map_constant_filter l _ _ 3, map_constant_filter l _ _ 0]
    · congr 1
      congr 1
      omega
    all_goals intro x hx; cases hp : p x <;> cases hq : q x <;> simp_all [tag]
  have list_card (S : Finset (Fin 21)) (p : Fin 21→Prop)
      [DecidablePred p] : (S.toList.filter (fun x=>decide (p x))).length=(S.filter p).card := by
    have hEq : (S.toList.filter (fun x=>decide (p x))).toFinset=S.filter p := by
      ext x
      simp
    rw [←hEq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]
  have valid_graph (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (hS : S.card=9)
      (hI : C.IsIndepSet (S : Set (Fin 21))) (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
      (l : List (Fin 21)) (hl : l.length=9) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (a b d : Nat)
      (hcat : l.map (fun u=>tag (decide (C.Adj x u)) (decide (C.Adj y u)))=cats a b d)
      (f : List Nat) (hf : valid a b d (decide (C.Adj x y)) f=true) : target ⊑ Cᶜ := by
    classical
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨⟨hfl,hfn⟩,hfr⟩,hcheck⟩:=hf
    let g (i : Fin 11) := if hi : i.val<9 then l[i.val]'(by omega) else if i.val=9 then x else y
    have gS (i : Fin 11) (hi : i.val<9) : g i∈S := by
      simp only [g,dif_pos hi]
      exact hs _ (List.getElem_mem _)
    have gNot (i : Fin 11) (hi : ¬i.val<9) : g i∉S := by
      simp only [g,dif_neg hi]
      split <;> assumption
    have gInj : Function.Injective g := by
      intro i j heq
      by_cases hi : i.val<9 <;> by_cases hj : j.val<9
      · simp only [g,dif_pos hi,dif_pos hj] at heq
        exact Fin.ext (hn.getElem_inj_iff.mp heq)
      · exact (gNot j hj (heq ▸ gS i hi)).elim
      · exact (gNot i hi (heq.symm ▸ gS j hj)).elim
      · simp only [g,dif_neg hi,dif_neg hj] at heq
        by_cases hi9 : i.val=9 <;> by_cases hj9 : j.val=9
        · exact Fin.ext (by omega)
        · simp [hi9,hj9] at heq; exact (hxy heq).elim
        · simp [hi9,hj9] at heq; exact (hxy heq.symm).elim
        · exact Fin.ext (by omega)
    have lowHigh (i j : Fin 11) (hi : i.val<9) (hj : ¬j.val<9) (ha : C.Adj (g i) (g j)) :
        ((cats a b d)[i.val]!).testBit (j.val-9)=true := by
      have hl' : i.val<l.length := by omega
      have hcl : i.val<(cats a b d).length := by rw [←hcat,List.length_map]; omega
      rw [←hcat,getElem!_pos _ _ (by simp [hl']),List.getElem_map]
      have he : (j.val-9=0 ∨ j.val-9=1) := by omega
      rcases he with he|he
      · rw [he,tag_bit0]
        have hj9 : j.val=9 := by omega
        simpa [g,hi,hj,hj9,C.adj_comm] using ha
      · rw [he,tag_bit1]
        have hj9 : j.val≠9 := by omega
        simpa [g,hi,hj,hj9,C.adj_comm] using ha
    have sound (i j : Fin 11) (ha : C.Adj (g i) (g j)) : adjB a b d (decide (C.Adj x y)) i.val j.val=true := by
      by_cases hi : i.val<9 <;> by_cases hj : j.val<9
      · exact (hI (gS i hi) (gS j hj) ha.ne ha).elim
      · simpa [adjB,hi,hj] using lowHigh i j hi hj ha
      · simpa [adjB,hi,hj] using lowHigh j i hj hi ha.symm
      · have hne : i≠j := fun h=>ha.ne (congrArg g h)
        have hval : i.val≠j.val := fun h=>hne (Fin.ext h)
        have hxy' : C.Adj x y := by
          by_cases hi9 : i.val=9 <;> by_cases hj9 : j.val=9
          · omega
          · simpa [g,hi,hj,hi9,hj9] using ha
          · simpa [g,hi,hj,hi9,hj9,C.adj_comm] using ha
          · omega
        simp [adjB,hi,hj,hval,hxy']
    let idx (i : Fin 11) : Fin 11 :=
      ⟨f[i.val]!,by apply hfr; rw [getElem!_pos f i.val (by omega)]; exact List.getElem_mem _⟩
    have idxInj : Function.Injective idx := by
      intro i j h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change f[i.val]! = f[j.val]! at hh
      rw [getElem!_pos f i.val (by omega),getElem!_pos f j.val (by omega)] at hh
      exact hfn.getElem_inj_iff.mp hh
    let F := g ∘ idx
    refine ⟨⟨⟨F,?_⟩,gInj.comp idxInj⟩⟩
    intro i j h
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>h.1 (idxInj (gInj he)),?_⟩
    intro ha
    have hs' := sound _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun he=>h.1 (Fin.ext he)
    change adjB a b d (decide (C.Adj x y)) f[i.val]! f[j.val]! = true at hs'
    have htb : (158495020111019088292975255562 : Nat).testBit (min i.val j.val*11+max i.val j.val)=false := by simpa using h.2
    rw [htb,hs'] at hc
    simp [hn'] at hc
  have cert_full (a b d : Fin 10) (e : Bool)
      (h : a.val+b.val+d.val≤9) (hc : e=true → d.val=0)
      (hg : gate (a.val+d.val) (b.val+d.val) d.val e) :
        valid a.val b.val d.val e (cert a.val b.val d.val e)=true := by
    have hh : ∀ a b d : Fin 10, ∀ e : Bool,
      a.val+b.val+d.val≤9 → (e=true → d.val=0) →
      gate (a.val+d.val) (b.val+d.val) d.val e →
      valid a.val b.val d.val e (cert a.val b.val d.val e)=true := by decide
    exact hh a b d e h hc hg
  change target ⊑ Cᶜ
  let p (u : Fin 21) := decide (C.Adj x u)
  let q (u : Fin 21) := decide (C.Adj y u)
  let l0 := S.toList
  let A := l0.filter (fun u=>p u && !q u)
  let B := l0.filter (fun u=>!p u && q u)
  let D := l0.filter (fun u=>p u && q u)
  let E := l0.filter (fun u=>!p u && !q u)
  let l := A++B++D++E
  have hperm : l.Perm l0 := tagged_partition l0 p q
  have hl : l.length=9 := hperm.length_eq.trans (by simp [l0,hS])
  have hn : l.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hs : ∀ u∈l,u∈S := fun u hu=>Finset.mem_toList.mp (hperm.mem_iff.mp hu)
  have hcat : l.map (fun u=>tag (p u) (q u))=cats A.length B.length D.length :=
    ordered_tags l0 p q (by simp [l0,hS])
  have hsum : A.length+B.length+D.length≤9 := by
    simp only [l,List.length_append] at hl
    omega
  have hP : (S.filter (C.Adj x)).card=A.length+D.length := by
    rw [←list_card]
    change (l0.filter p).length=_
    rw [←(hperm.filter p).length_eq]
    unfold l A B D E
    simp only [List.filter_append,List.filter_filter,List.length_append]
    have hp1 : (fun u=>p u && (p u && !q u)) = (fun u=>p u && !q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp2 : (fun u=>p u && (!p u && q u)) = (fun _ : Fin 21=>false) := by funext u; cases p u <;> cases q u <;> rfl
    have hp3 : (fun u=>p u && (p u && q u)) = (fun u=>p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp4 : (fun u=>p u && (!p u && !q u)) = (fun _ : Fin 21=>false) := by funext u; cases p u <;> cases q u <;> rfl
    rw [hp1,hp2,hp3,hp4]
    simp
  have hQ : (S.filter (C.Adj y)).card=B.length+D.length := by
    rw [←list_card]
    change (l0.filter q).length=_
    rw [←(hperm.filter q).length_eq]
    unfold l A B D E
    simp only [List.filter_append,List.filter_filter,List.length_append]
    have hp1 : (fun u=>q u && (p u && !q u)) = (fun _ : Fin 21=>false) := by funext u; cases p u <;> cases q u <;> rfl
    have hp2 : (fun u=>q u && (!p u && q u)) = (fun u=>!p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp3 : (fun u=>q u && (p u && q u)) = (fun u=>p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp4 : (fun u=>q u && (!p u && !q u)) = (fun _ : Fin 21=>false) := by funext u; cases p u <;> cases q u <;> rfl
    rw [hp1,hp2,hp3,hp4]
    simp
  have hc : decide (C.Adj x y)=true → D.length=0 := by
    intro he
    have hxy' := of_decide_eq_true he
    have hD : D=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      have h := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true] at h
      have h1 : C.Adj x u := of_decide_eq_true h.1
      have h2 : C.Adj y u := of_decide_eq_true h.2
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) h1.symm h2.symm hxy hxy'
    simp [hD]
  have hDcount : (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card=D.length := by
    rw [←list_card]
    unfold D l0 p q
    congr 1
    congr 1
    funext u
    simp
  have hg : gate (A.length+D.length) (B.length+D.length) D.length (decide (C.Adj x y)) := by
    simpa [gate,hP,hQ,hDcount] using hgate
  have hv := cert_full ⟨A.length,by omega⟩ ⟨B.length,by omega⟩ ⟨D.length,by omega⟩
    (decide (C.Adj x y)) hsum hc hg
  exact valid_graph C S hS hI x y hx hy hxy l hl hn hs A.length B.length D.length hcat _ hv

theorem nine_degree_five (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hd : ∀ v, (univ.filter (C.Adj v)).card≤5)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21))) :
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  classical
  let T := (Finset.univ : Finset (Fin 21)) \ S
  let a (x : Fin 21) := (S.filter (C.Adj x)).card
  have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ S),hS]
  have hOut (x : Fin 21) (hx : x∈T) : x∉S := (mem_sdiff.mp hx).2
  have hPos (x : Fin 21) (hx : x∈T) : 1≤a x := by
    by_contra h
    have he : a x=0 := by omega
    have hN : ∀ y∈S, ¬C.Adj x y := by
      intro y hy ha
      have hmem : y∈S.filter (C.Adj x) := mem_filter.mpr ⟨hy,ha⟩
      exact (Finset.card_pos.mpr ⟨y,hmem⟩).ne' he
    have hI : C.IsIndepSet ((insert x S : Finset (Fin 21)) : Set (Fin 21)) := by
      intro y hy z hz hne hadj
      simp only [Finset.mem_coe,mem_insert] at hy hz
      rcases hy with rfl|hy <;> rcases hz with rfl|hz
      · exact hne rfl
      · exact hN _ hz hadj
      · exact hN _ hy hadj.symm
      · exact hi hy hz hne hadj
    have hh := hα _ hI
    rw [card_insert_of_notMem (hOut x hx),hS] at hh
    omega
  have hsum : ∑ x∈T, a x ≤45 := by
    calc
      ∑ x∈T, a x = ∑ x∈T, ∑ s∈S, if C.Adj x s then (1:Nat) else 0 := by
        apply sum_congr rfl
        intro x hx
        exact Finset.card_filter _ _
      _ = ∑ s∈S, ∑ x∈T, if C.Adj s x then (1:Nat) else 0 := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro s hs
        apply sum_congr rfl
        intro x hx
        simp [C.adj_comm]
      _ = ∑ s∈S, (T.filter (C.Adj s)).card := by
        apply sum_congr rfl
        intro s hs
        exact (Finset.card_filter _ _).symm
      _ ≤ ∑ s∈S, 5 := by
        apply sum_le_sum
        intro s hs
        exact (card_le_card (filter_subset_filter _ (subset_univ T))).trans (hd s)
      _ = 45 := by simp [hS]
  by_contra hNo
  have hpair : ∀ x y : Fin 21, x∈T → y∈T → x≠y → a x≤3 → 4≤a y := by
    intro x y hx hy hxy hxa
    by_contra h
    exact hNo (full_attachment_gate C ht S hS hi x y (hOut _ hx) (hOut _ hy) hxy
      (Or.inl ⟨hxa,by change a y≤3; omega⟩))
  have hlow : ∃ x∈T, a x≤3 := by
    by_contra hn
    push Not at hn
    have hh : (∑ x∈T, 4)≤∑ x∈T,a x := by
      apply sum_le_sum
      intro x hx
      have h := hn x hx
      omega
    simp [hT] at hh
    omega
  obtain ⟨x,hx,hxa⟩ := hlow
  let U := T.erase x
  have hU : U.card=11 := by simp [U,card_erase_of_mem hx,hT]
  have hUge (y : Fin 21) (hy : y∈U) : 4≤a y :=
    hpair x y hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm hxa
  have hbound : ∑ y∈U, a y ≤44 := by
    have hh : (∑ y∈U,a y)+a x=∑ y∈T,a y := sum_erase_add _ _ hx
    have hp := hPos x hx
    omega
  have hsumU : 44≤∑ y∈U,a y := by
    have hh : (∑ y∈U,4)≤∑ y∈U,a y := sum_le_sum (fun y hy=>hUge y hy)
    simpa [hU] using hh
  have hax : a x≤1 := by
    have hh : (∑ y∈U,a y)+a x=∑ y∈T,a y := sum_erase_add _ _ hx
    omega
  have hUeq (y : Fin 21) (hy : y∈U) : a y≤4 := by
    let W := U.erase y
    have hW : W.card=10 := by simp [W,card_erase_of_mem hy,hU]
    have hh : 40≤∑ z∈W,a z := by
      have h : (∑ z∈W,4)≤∑ z∈W,a z := sum_le_sum (fun z hz=>hUge z (mem_erase.mp hz).2)
      simpa [hW] using h
    have heq : (∑ z∈W,a z)+a y=∑ z∈U,a z := sum_erase_add _ _ hy
    omega
  have hyN : ∃ y∈U, ¬C.Adj x y := by
    by_contra hh
    push Not at hh
    have hsub : U⊆univ.filter (C.Adj x) := fun y hy=>mem_filter.mpr ⟨mem_univ _,hh y hy⟩
    have h := (card_le_card hsub).trans (hd x)
    omega
  obtain ⟨y,hy,hyN⟩ := hyN
  exact hNo (full_attachment_gate C ht S hS hi x y (hOut _ hx) (hOut _ (mem_erase.mp hy).2)
    (mem_erase.mp hy).1.symm (Or.inr ⟨hyN,Or.inl ⟨by change a x≤2; omega,hUeq y hy⟩⟩))

/-- Hosts with no independent nine-set. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Nine-set hosts at degree at least six, with all favorable two-attachment patterns excluded. -/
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
    let G : SimpleGraph (Fin 11) := { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro h1 h2 C ht hd hα
  by_cases hn : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8
  · exact h1 C ht hd hn
  push Not at hn
  obtain ⟨S,hi,hS⟩:=hn
  have h9 : S.card=9 := by have hh:=hα S hi; omega
  by_cases hdeg : ∀ v, (univ.filter (C.Adj v)).card≤5
  · exact nine_degree_five C ht hdeg hα S h9 hi
  push Not at hdeg
  obtain ⟨v,hv⟩:=hdeg
  by_cases hgate : ∃ (T : Finset (Fin 21)) (x y : Fin 21), T.card=9 ∧
      C.IsIndepSet (T : Set (Fin 21)) ∧ x∉T ∧ y∉T ∧ x≠y ∧
      (let a := (T.filter (C.Adj x)).card
      let b := (T.filter (C.Adj y)).card
      let d := (T.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))
  · obtain ⟨T,x,y,hT,hiT,hx,hy,hxy,hg⟩:=hgate
    exact full_attachment_gate C ht T hT hiT x y hx hy hxy hg
  · apply h2 C ht hd hα ⟨S,h9,hi⟩ ⟨v,by omega⟩
    intro T x y hT hiT hx hy hxy hg
    exact hgate ⟨T,x,y,hT,hiT,hx,hy,hxy,hg⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1
