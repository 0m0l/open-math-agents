import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Exclude exactly four exterior branches. The six triangle-free,
square-free four-centre graphs are normalized by their private leaf lists,
with consecutive pairs on the remaining vertices. Explicit kernel-checked
embeddings cover every model except three orientations of two paths; those
contradict the attachment gate after changing the independent nine-set. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_0_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row0_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12538390571202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 0 2 2 c d = true → good 0 2 2 c d (row0_2_2[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 0 a b c d=true → ∃ n, good 0 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_0_0 c d h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_1_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row1_1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10398823640652,24890558435952,16094988653168,0,0,0,0,0,0,24889491140172,18611873813618,0,0,0,0,0,0,0,20954448431648,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25594520586402,9913538884722,0,0,0,0,0,0,0,10334451707982,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10335089003562,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24965612243172,11834396832882,0,0,0,0,0,0,0,11833329537102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12538390571202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13979622910212,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 1 1 1 c d = true → good 1 1 1 c d (row1_1_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 1 1 2 c d = true → good 1 1 2 c d (row1_1_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 1 1 3 c d = true → good 1 1 3 c d (row1_1_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 1 2 1 c d = true → good 1 2 1 c d (row1_2_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 1 2 2 c d = true → good 1 2 2 c d (row1_2_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 1 3 1 c d = true → good 1 3 1 c d (row1_3_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_1 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 1 a b c d=true → ∃ n, good 1 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_1_0.1 c d h⟩
  · exact ⟨_,certificate_bucket_1_0.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_1_0.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_1_0.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_1_0.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_1_0.2.2.2.2.2 c d h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_2_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row2_0_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,10397898533440,25645422644322,20954462439456,25645497862176,25645497862176,0,0,0,0,25645386984522,14796875501678,25053621301358,25644459763776,0,0,0,0,0,16317963864578,25208413098608,16258065281648,0,0,0,0,0,0,25352461257218,18611880203378,0,0,0,0,0,0,0,20954448431618,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_0_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,25645456189992,12597823017070,24933364306030,25644459771936,0,0,0,0,0,12596755762240,25169226928752,25628812315176,0,0,0,0,0,0,25590139752012,18651775420448,0,0,0,0,0,0,0,20953759696928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_0_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,13981501679620,25062357078640,13947374965360,0,0,0,0,0,0,25590777047592,13980461600320,0,0,0,0,0,0,0,13980998340160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_0_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,25205895530500,16266803025010,0,0,0,0,0,0,0,16265735786560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_0_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,18608859457540,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,25644253776102,10398859308642,25036609196142,25645497493506,0,0,0,0,0,10398823640652,24890558435952,16094988653168,0,0,0,0,0,0,24889491140172,18611873813618,0,0,0,0,0,0,0,20954448431648,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,10398892846122,25174024041072,14179433230960,0,0,0,0,0,0,25594520586402,9913538884722,0,0,0,0,0,0,0,10334451707982,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,25309861063722,16266924430450,0,0,0,0,0,0,0,10335089003562,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_1_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,18608859419200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,12596682107142,24916419334242,11980479173232,0,0,0,0,0,0,24965612243172,11834396832882,0,0,0,0,0,0,0,11833329537102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 2 0 1 c d = true → good 2 0 1 c d (row2_0_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 0 2 c d = true → good 2 0 2 c d (row2_0_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 0 3 c d = true → good 2 0 3 c d (row2_0_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 0 4 c d = true → good 2 0 4 c d (row2_0_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 0 5 c d = true → good 2 0 5 c d (row2_0_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 1 1 c d = true → good 2 1 1 c d (row2_1_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 1 2 c d = true → good 2 1 2 c d (row2_1_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 1 3 c d = true → good 2 1 3 c d (row2_1_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 1 4 c d = true → good 2 1 4 c d (row2_1_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 2 1 c d = true → good 2 2 1 c d (row2_2_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_2_1 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row2_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,24966719531202,12117862438002,0,0,0,0,0,0,0,12538390571202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_2_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,12253699460652,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,25061216176422,13921873621602,0,0,0,0,0,0,0,13979622910212,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_3_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,13980730198242,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_4_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,16265662130502,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 2 2 2 c d = true → good 2 2 2 c d (row2_2_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 2 3 c d = true → good 2 2 3 c d (row2_2_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 3 1 c d = true → good 2 3 1 c d (row2_3_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 3 2 c d = true → good 2 3 2 c d (row2_3_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 2 4 1 c d = true → good 2 4 1 c d (row2_4_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_2 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 2 a b c d=true → ∃ n, good 2 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_2_0.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_0.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_2_1.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_1.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_1.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_1.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_2_1.2.2.2.2 c d h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_3_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row3_0_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25645497616962,10397898525280,25645422644322,20954462439456,25645497862176,25645497862176,0,0,0,10397898533440,25645386984522,14796835565678,25644459763776,25644459763776,0,0,0,0,25644988402242,16265969150048,25208373162608,25644849237066,0,0,0,0,0,18608873957408,25354478692448,18611840267378,0,0,0,0,0,0,25498897115168,20956969183328,0,0,0,0,0,0,0,23299873990688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,11645049793600,25645456189992,12597881507950,25644459771936,25644459771936,0,0,0,0,25644988385832,11628361895500,25169226928752,25628812315176,0,0,0,0,0,12597447396940,25590139752012,18603250340978,0,0,0,0,0,0,25500542724128,20989310192168,0,0,0,0,0,0,0,23302056339488,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25644451424292,13920917016160,25062447026800,25644415126056,0,0,0,0,0,13920917024320,25590777047592,13956198470770,0,0,0,0,0,0,25062012915790,13980997292110,0,0,0,0,0,0,0,23299499289128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16263284944960,25208414163040,16266924430450,0,0,0,0,0,0,25208414171200,16315312018000,0,0,0,0,0,0,0,16266490319440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25352295707200,18611881398880,0,0,0,0,0,0,0,18611881407040,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954249327680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10398936247362,25644253776102,10398859308642,25036609196142,25645497493506,0,0,0,0,25645361064132,10398823640652,24890558435952,25641674395656,0,0,0,0,0,10398425066562,24889491140172,18611873813618,0,0,0,0,0,0,25594417942092,20951578659848,0,0,0,0,0,0,0,23299885541378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25645365381282,10398892846122,25174024041072,25642276139016,0,0,0,0,0,10398425041962,25594520586402,9913538884722,0,0,0,0,0,0,25594393964622,10334451707982,0,0,0,0,0,0,0,23297895083528,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10397888088612,25309861063722,16266924430450,0,0,0,0,0,0,25593326668842,10335089003562,0,0,0,0,0,0,0,16266490319440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_1_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25594017254442,18607197604360,0,0,0,0,0,0,0,18607799347720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 3 0 1 c d = true → good 3 0 1 c d (row3_0_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 0 2 c d = true → good 3 0 2 c d (row3_0_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 0 3 c d = true → good 3 0 3 c d (row3_0_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 0 4 c d = true → good 3 0 4 c d (row3_0_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 0 5 c d = true → good 3 0 5 c d (row3_0_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 0 6 c d = true → good 3 0 6 c d (row3_0_6[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 1 1 c d = true → good 3 1 1 c d (row3_1_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 1 2 c d = true → good 3 1 2 c d (row3_1_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 1 3 c d = true → good 3 1 3 c d (row3_1_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 1 4 c d = true → good 3 1 4 c d (row3_1_4[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_3_1 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row3_1_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954263013380,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24916498239042,12596682107142,24916419334242,11980479173232,0,0,0,0,0,12597789395172,24965612243172,11834396832882,0,0,0,0,0,0,24915985092162,11833329537102,0,0,0,0,0,0,0,12538287919182,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12597793712322,24966719531202,12117862438002,0,0,0,0,0,0,24959234664642,12538390571202,0,0,0,0,0,0,0,12538232361552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_2_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24915448114212,12253699460652,0,0,0,0,0,0,0,12537165065772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_2_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12537887231532,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13921954492482,25061216176422,13921873621602,0,0,0,0,0,0,25062323464452,13979622910212,0,0,0,0,0,0,0,13921439379522,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_3_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25062327781602,13980730198242,0,0,0,0,0,0,0,13973245331682,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_3_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13920902401572,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_4_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25205708100162,16265662130502,0,0,0,0,0,0,0,16266769418532,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_4_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16266773735682,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 3 1 5 c d = true → good 3 1 5 c d (row3_1_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 2 1 c d = true → good 3 2 1 c d (row3_2_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 2 2 c d = true → good 3 2 2 c d (row3_2_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 2 3 c d = true → good 3 2 3 c d (row3_2_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 2 4 c d = true → good 3 2 4 c d (row3_2_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 3 1 c d = true → good 3 3 1 c d (row3_3_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 3 2 c d = true → good 3 3 2 c d (row3_3_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 3 3 c d = true → good 3 3 3 c d (row3_3_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 4 1 c d = true → good 3 4 1 c d (row3_4_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 3 4 2 c d = true → good 3 4 2 c d (row3_4_2[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_3_2 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row3_5_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,18608640439362,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 3 5 1 c d = true → good 3 5 1 c d (row3_5_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_3 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 3 a b c d=true → ∃ n, good 3 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_3_0.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_0.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_3_1.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_3_2 c d h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_4_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row4_1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10398936247362,24830018497602,10398858391662,25036609196142,25645493038146,0,0,0,0,25644864285762,10397888326722,24828978441282,25644989721666,0,0,0,0,0,10398425066562,24829515181122,18611875123808,0,0,0,0,0,0,25594382298700,20956968031328,0,0,0,0,0,0,0,23299872691808,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25644327430692,10397351471652,24828441586212,25644452866596,0,0,0,0,0,10398770457642,24826840673322,9913538884722,0,0,0,0,0,0,25594393964622,10334451707982,0,0,0,0,0,0,0,14737241976910,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10397888088612,24828978203172,16266925740640,0,0,0,0,0,0,25593326668842,10335089003562,0,0,0,0,0,0,0,16266490319440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_1_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25352305153120,18611890852960,0,0,0,0,0,0,0,18608823637600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_1_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954260739680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24916498239042,11645039464002,24916418286192,11980479173232,0,0,0,0,0,12597292617282,24964806790722,11643999407682,0,0,0,0,0,0,24915985092162,11644536147522,0,0,0,0,0,0,0,23298834655238,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12596755762212,24964806675492,11643462552612,0,0,0,0,0,0,24916298894892,11641326734892,0,0,0,0,0,0,0,12538232361552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_2_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24915448114212,11643999169572,0,0,0,0,0,0,0,12537165065772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_2_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20953757476870,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13921954492482,25059329765442,13921872442482,0,0,0,0,0,0,25061826687042,13978314141762,0,0,0,0,0,0,0,13921439379522,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 4 1 1 c d = true → good 4 1 1 c d (row4_1_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 1 2 c d = true → good 4 1 2 c d (row4_1_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 1 3 c d = true → good 4 1 3 c d (row4_1_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 1 4 c d = true → good 4 1 4 c d (row4_1_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 1 5 c d = true → good 4 1 5 c d (row4_1_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 2 1 c d = true → good 4 2 1 c d (row4_2_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 2 2 c d = true → good 4 2 2 c d (row4_2_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 2 3 c d = true → good 4 2 3 c d (row4_2_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 2 4 c d = true → good 4 2 4 c d (row4_2_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 3 1 c d = true → good 4 3 1 c d (row4_3_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_4_1 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row4_3_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25061289831972,13978314026532,0,0,0,0,0,0,0,13921721593902,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_3_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13920902401572,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_4_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25205708100162,16263270437442,0,0,0,0,0,0,0,16266272641602,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_4_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16265735786532,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_5_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,18608640439362,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 4 3 2 c d = true → good 4 3 2 c d (row4_3_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 3 3 c d = true → good 4 3 3 c d (row4_3_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 4 1 c d = true → good 4 4 1 c d (row4_4_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 4 2 c d = true → good 4 4 2 c d (row4_4_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 4 5 1 c d = true → good 4 5 1 c d (row4_5_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_4 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 4 a b c d=true → ∃ n, good 4 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_4_0.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_0.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_4_1.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_1.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_1.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_1.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_4_1.2.2.2.2 c d h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_5_0 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row5_0_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10398936607328,25644459780162,10397898517088,25352308131906,20954263849026,25645497845826,25645497845826,0,0,25643922802242,11645049777248,24915460631648,20954462423106,25645497845826,25645497845826,0,0,0,13921955098208,25059342167648,13920917007968,25644459755586,25644459755586,0,0,0,0,25205708828768,16263284928608,25208414154848,1,0,0,0,0,0,18608641290848,25352295690848,18611881390688,0,0,0,0,0,0,25498896315488,20954249311328,0,0,0,0,0,0,0,23299873060448,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25645497616962,10397898548320,25645421858412,20954462330916,25645497753636,25645497753636,0,0,0,10397898533440,25644451662402,14796835565678,25645497493536,25645497493536,0,0,0,0,25644988402242,16265969150048,25208373162608,25644989811786,0,0,0,0,0,18608873957408,25354478692448,18611840267378,0,0,0,0,0,0,25498897115168,20956969183328,0,0,0,0,0,0,0,23299873990688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12597957289990,25643914807332,12597882556000,25643922800676,25643922800676,0,0,0,0,25645365381672,12597825163360,25169226928752,25643922540576,0,0,0,0,0,12597292568140,25590139752012,18603250340978,0,0,0,0,0,0,24967189139020,20989310192168,0,0,0,0,0,0,0,23302056339488,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25644451424292,13920917054560,25062448205920,1,0,0,0,0,0,13981500639460,25590777047592,13956199780960,0,0,0,0,0,0,25061826629710,13980997292110,0,0,0,0,0,0,0,13981199798350,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16267004422150,25208414209120,16266925740640,0,0,0,0,0,0,25205894359300,16266805187680,0,0,0,0,0,0,0,16266272576080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25352305199110,18611881452640,0,0,0,0,0,0,0,18608858155300,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954260793350,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_1_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25645497624612,10397898533442,25645394701932,20957102378016,25645495389216,25645495389216,0,0,0,10397361563202,25644327430722,14796875378798,25644459755586,25644459755586,0,0,0,0,25644988402242,16267006642178,25208412975728,25644847270986,0,0,0,0,0,18608873349638,25352307419138,18611880080498,0,0,0,0,0,0,25498896384518,20954263013378,0,0,0,0,0,0,0,23299873137158,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10398936247362,24830018497602,10398858391662,25036609196142,25645497485856,0,0,0,0,25644864285762,10397888326722,24828978441282,25641103970346,0,0,0,0,0,10398425066562,24829515181122,18611873813618,0,0,0,0,0,0,25594382298700,20951578659848,0,0,0,0,0,0,0,23299885541378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25644327430692,10397351471652,24828441586212,25644459395616,0,0,0,0,0,10398770457642,24826840673322,9913538884722,0,0,0,0,0,0,25594393964622,10334451707982,0,0,0,0,0,0,0,14737241976910,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 5 0 0 c d = true → good 5 0 0 c d (row5_0_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 1 c d = true → good 5 0 1 c d (row5_0_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 2 c d = true → good 5 0 2 c d (row5_0_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 3 c d = true → good 5 0 3 c d (row5_0_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 4 c d = true → good 5 0 4 c d (row5_0_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 5 c d = true → good 5 0 5 c d (row5_0_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 0 6 c d = true → good 5 0 6 c d (row5_0_6[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 1 0 c d = true → good 5 1 0 c d (row5_1_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 1 1 c d = true → good 5 1 1 c d (row5_1_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 1 2 c d = true → good 5 1 2 c d (row5_1_2[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_5_1 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row5_1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10397888088612,24828978203172,16266925740640,0,0,0,0,0,0,25593326668842,10335089003562,0,0,0,0,0,0,0,16266490319440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_1_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25352305153120,18611890852960,0,0,0,0,0,0,0,18608823637600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_1_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954260739680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_2_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12597959510052,24967457458212,12597823025262,24933397860462,25644459771906,0,0,0,0,24914923685442,12596755762242,24966417386562,25628812446216,0,0,0,0,0,12597448313922,24966954126402,18650707470338,0,0,0,0,0,0,25497858294278,20953759696898,0,0,0,0,0,0,0,23298835046918,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24916498239042,11645039464002,24916418286192,11980479173232,0,0,0,0,0,12597292617282,24964806790722,11643999407682,0,0,0,0,0,0,24915985092162,11644536147522,0,0,0,0,0,0,0,23298845362178,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12596755762212,24964806675492,11643462552612,0,0,0,0,0,0,24916298894892,11641326734892,0,0,0,0,0,0,0,12538232361552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_2_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24915448114212,11643999169572,0,0,0,0,0,0,0,12537165065772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_2_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20953757476870,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_3_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25062527133732,13981501679652,25062357086832,13947408519792,0,0,0,0,0,13920380069442,25061289832002,13980461600322,0,0,0,0,0,0,25062013963842,13980998340162,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13921954492482,25059329765442,13921872442482,0,0,0,0,0,0,25061826687042,13978314141762,0,0,0,0,0,0,0,13921439379522,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 5 1 3 c d = true → good 5 1 3 c d (row5_1_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 1 4 c d = true → good 5 1 4 c d (row5_1_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 1 5 c d = true → good 5 1 5 c d (row5_1_5[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 2 0 c d = true → good 5 2 0 c d (row5_2_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 2 1 c d = true → good 5 2 1 c d (row5_2_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 2 2 c d = true → good 5 2 2 c d (row5_2_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 2 3 c d = true → good 5 2 3 c d (row5_2_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 2 4 c d = true → good 5 2 4 c d (row5_2_4[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 3 0 c d = true → good 5 3 0 c d (row5_3_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 3 1 c d = true → good 5 3 1 c d (row5_3_1[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem certificate_bucket_5_2 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  let row5_3_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25061289831972,13978314026532,0,0,0,0,0,0,0,13921721593902,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_3_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,13920902401572,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_4_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16267006642212,25205895530532,16266803033202,0,0,0,0,0,0,25207877224002,16265735786562,0,0,0,0,0,0,0,16266491498562,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_4_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25205708100162,16263270437442,0,0,0,0,0,0,0,16266272641602,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_4_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16265735786532,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_5_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,25352307419172,18608859457572,0,0,0,0,0,0,0,18611344467522,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_5_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,18608640439362,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_6_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20954263013412,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ c d : Fin 9, eligible 5 3 2 c d = true → good 5 3 2 c d (row5_3_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 3 3 c d = true → good 5 3 3 c d (row5_3_3[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 4 0 c d = true → good 5 4 0 c d (row5_4_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 4 1 c d = true → good 5 4 1 c d (row5_4_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 4 2 c d = true → good 5 4 2 c d (row5_4_2[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 5 0 c d = true → good 5 5 0 c d (row5_5_0[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 5 1 c d = true → good 5 5 1 c d (row5_5_1[(c.val*9+d.val)]!)) ∧
  (∀ c d : Fin 9, eligible 5 6 0 c d = true → good 5 6 0 c d (row5_6_0[(c.val*9+d.val)]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem closed_core_5 :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))


  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d



  ∀ a b c d : Fin 9, eligible 5 a b c d=true → ∃ n, good 5 a b c d n := by
  intro code core need eligible prefixOK edge decode mask exceptional good a b c d h
  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    have hp := prefix_of_eligible _ _ _ _ _ h
    revert hp
    decide
  · exact ⟨_,certificate_bucket_5_0.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_0.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_1.2.2.2.2.2.2.2.2.2 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.2.2.2.2.1 c d h⟩
  · exact ⟨_,certificate_bucket_5_2.2.2.2.2.2.2.2 c d h⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem checked_code_closed :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let pairBit (i j : Fin 4) : Fin 6 :=
    Fin.ofNat 6 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5)

  let rawCore (e : Fin 64) (i j : Fin 4) : Bool :=
    if i=j then false else e.val.testBit (pairBit i j).val

  let rawEncode (p : Fin 6→Bool) : Fin 64 :=
    Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))

  let coreReorder (r : Fin 64) : Nat :=
    ![1824,1825,1729,1826,1249,1442,962,1827,1609,1802,1682,1830,1828,1829,1733,1830,1129,1418,1444,1445,1178,1446,1253,1446,458,1803,1613,1830,1133,1446,1735,1830,625,964,914,965,794,869,966,966,434,461,1683,1830,629,1831,966,1830,314,365,245,1447,1179,1446,966,1446,462,462,462,1830,462,1446,966,1830] r

  let perm (r : Fin 64) (i : Fin 4) : Fin 4 :=
    Fin.ofNat 4 (coreReorder r / 8 / 4^i.val)

  let kind (r : Fin 64) : Nat := coreReorder r % 8

  ∀ r : Fin 64,
      if kind r<6 then
        ∀ i j : Fin 4, rawCore r (perm r i) (perm r j)=core (Fin.ofNat 6 (kind r)) i j
      else if kind r=6 then
        rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 0) (perm r 2)=true ∧
        rawCore r (perm r 1) (perm r 2)=true
      else
        rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 1) (perm r 2)=true ∧
        rawCore r (perm r 2) (perm r 3)=true ∧ rawCore r (perm r 3) (perm r 0)=true := by decide

set_option maxRecDepth 30000 in
theorem path_edges_closed :
  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  core 5 3 0=true ∧ core 5 0 1=true ∧ core 5 1 2=true ∧ core 5 2 1=true ∧
    core 5 1 0=true ∧ core 5 0 3=true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 30000 in
theorem four_branch_gate (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : (∀ (S : Finset (Fin 21)) (x y : Fin 21), S.card=9 →
      C.IsIndepSet (S : Set (Fin 21)) → x∉S → y∉S → x≠y →
      ¬ (let a := (S.filter (C.Adj x)).card
      let b := (S.filter (C.Adj y)).card
      let d := (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card
      (a≤3 ∧ b≤3) ∨ (¬C.Adj x y ∧
        ((a≤2 ∧ b≤4) ∨ (b≤2 ∧ a≤4) ∨
         (a=3 ∧ b=4 ∧ 1≤d) ∨ (a=4 ∧ b=3 ∧ 1≤d) ∨
         (a=4 ∧ b=4 ∧ d=4))))))
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hB : (((univ : Finset (Fin 21)) \ S).filter (fun a=>2≤(((univ : Finset (Fin 21)) \ S).filter (C.Adj a)).card)).card=4) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }

  let gate (x y d : Nat) (e : Bool) : Prop :=
    (x≤3 ∧ y≤3) ∨ (e=false ∧
      ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
       (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
       (x=4 ∧ y=4 ∧ d=4)))
  letI instGate (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance

  let graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
    gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
      (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))

  /- A finite graph of maximum degree one can be listed in consecutive pairs,
  with its isolated vertices following the pairs. -/
  have pair_order (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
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

  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c

  have no_branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
      (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
    by_contra h
    exact hn ⟨b,hb,c,hc,h,hab,hac⟩

  have large_attachment_not_branch (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (hS : S.card=9)
      (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ graphGate C S a b)
      (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card) :
      ¬ branch C ((univ : Finset (Fin 21)) \ S) x := by
    classical
    rintro ⟨y,hy,z,hz,hyz,hxy,hxz⟩
    have hyn : y∉S := (mem_sdiff.mp hy).2
    have hzn : z∉S := (mem_sdiff.mp hz).2
    have hnyz : ¬C.Adj y z := (C.isIndepSet_neighborSet_of_triangleFree ht x) hxy hxz hyz
    let A := S.filter (C.Adj x)
    let B := S.filter (C.Adj y)
    let D := S.filter (C.Adj z)
    have hsub (v : Fin 21) (hv : C.Adj x v) : S.filter (C.Adj v)⊆S\A := by
      intro u hu
      obtain ⟨huS,hvu⟩:=mem_filter.mp hu
      apply mem_sdiff.mpr
      refine ⟨huS,?_⟩
      intro huA
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) (mem_filter.mp huA).2.symm hvu.symm hv.ne hv
    have hc : (S\A).card ≤4 := by
      rw [card_sdiff_of_subset (filter_subset _ _),hS]
      omega
    have hBD : (B∪D).card≤4 := (card_le_card (union_subset (hsub y hxy) (hsub z hxz))).trans hc
    have hB : B.card≤4 := (card_le_card (subset_union_left : B⊆B∪D)).trans hBD
    have hD : D.card≤4 := (card_le_card (subset_union_right : D⊆B∪D)).trans hBD
    have hsum := card_union_add_card_inter B D
    have hIle : (B∩D).card≤B.card := card_le_card inter_subset_left
    have hI : S.filter (fun u=>C.Adj y u ∧ C.Adj z u)=B∩D  := by
      ext u
      constructor
      · intro h
        obtain ⟨hs,h1,h2⟩:=mem_filter.mp h
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,h1⟩,mem_filter.mpr ⟨hs,h2⟩⟩
      · intro h
        obtain ⟨h1,h2⟩:=mem_inter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
    apply hgate y z hyn hzn hyz
    unfold graphGate gate
    rw [hI]
    change (B.card≤3 ∧ D.card≤3) ∨ (decide (C.Adj y z)=false ∧ _) 
    simp only [decide_eq_false_iff_not.mpr hnyz,true_and]
    change (B.card≤3 ∧ D.card≤3) ∨ ((B.card≤2 ∧ D.card≤4) ∨ (D.card≤2 ∧ B.card≤4) ∨
      (B.card=3 ∧ D.card=4 ∧ 1≤(B∩D).card) ∨ (B.card=4 ∧ D.card=3 ∧ 1≤(B∩D).card) ∨
      (B.card=4 ∧ D.card=4 ∧ (B∩D).card=4))
    omega

  let allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
    ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
      ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b

  have adj_attach_disjoint (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b) :
      Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (C.isIndepSet_neighborSet_of_triangleFree ht u)
      (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hab.ne hab

  have nonempty_attachment (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
      (a : Fin 21) (ha : a∉S) : 1≤(S.filter (C.Adj a)).card := by
    by_contra h
    have he : (S.filter (C.Adj a)).card=0 := by omega
    have hnone (b : Fin 21) (hb : b∈S) : ¬C.Adj a b := by
      intro hab
      have hpos : 0<(S.filter (C.Adj a)).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩
      omega
    have hind : C.IsIndepSet ((insert a S : Finset (Fin 21)) : Set (Fin 21)) := by
      intro b hb c hc hne had
      simp only [Finset.mem_coe,mem_insert] at hb hc
      rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · exact hne rfl
      · exact hnone _ hc had
      · exact hnone _ hb had.symm
      · exact hi hb hc hne had
    have hbound := hα _ hind
    rw [card_insert_of_notMem ha,hS] at hbound
    omega



  have pair_attachment_union_five (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y) :
      5≤(S.filter (C.Adj x)∪S.filter (C.Adj y)).card := by
    classical
    let A := S.filter (C.Adj x)
    let B := S.filter (C.Adj y)
    have ha : A.card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg x hx (by change 5≤A.card; omega) hbx
    have hb : B.card≤4 := by
      by_contra hh
      exact large_attachment_not_branch C ht S hS hg y hy (by change 5≤B.card; omega) hby
    have ha1 : 1≤A.card := nonempty_attachment C hα S hS hI x hx
    have hb1 : 1≤B.card := nonempty_attachment C hα S hS hI y hy
    have hIeq : S.filter (fun u=>C.Adj x u ∧ C.Adj y u)=A∩B  := by
      ext u
      constructor
      · intro h
        obtain ⟨hs,h1,h2⟩:=mem_filter.mp h
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,h1⟩,mem_filter.mpr ⟨hs,h2⟩⟩
      · intro h
        obtain ⟨h1,h2⟩:=mem_inter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
    have hsum:=card_union_add_card_inter A B
    have hunA:=card_le_card (subset_union_left : A⊆A∪B)
    have hunB:=card_le_card (subset_union_right : B⊆A∪B)
    change 5≤(A∪B).card
    by_contra hh
    apply hg x y hx hy hxy
    unfold graphGate gate
    rw [hIeq]
    change (A.card≤3 ∧ B.card≤3) ∨ (decide (C.Adj x y)=false ∧ _)
    by_cases hadj : C.Adj x y
    · have hds := adj_attach_disjoint C ht S x y hadj
      change Disjoint A B at hds
      rw [card_union_of_disjoint hds] at hh
      exact Or.inl ⟨by omega,by omega⟩
    · simp only [decide_eq_false_iff_not.mpr hadj,true_and]
      change (A.card≤3 ∧ B.card≤3) ∨ ((A.card≤2 ∧ B.card≤4) ∨ (B.card≤2 ∧ A.card≤4) ∨
        (A.card=3 ∧ B.card=4 ∧ 1≤(A∩B).card) ∨ (A.card=4 ∧ B.card=3 ∧ 1≤(A∩B).card) ∨
        (A.card=4 ∧ B.card=4 ∧ (A∩B).card=4))
      omega

  have no_branch_square (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x) : False := by
    classical
    let A := S.filter (C.Adj x)∪S.filter (C.Adj z)
    let B := S.filter (C.Adj y)∪S.filter (C.Adj w)
    have hA : 5≤A.card := pair_attachment_union_five C ht hα S hS hI hg x z hx hz hxz hbx hbz
    have hB : 5≤B.card := pair_attachment_union_five C ht hα S hS hI hg y w hy hw hyw hby hbw
    have hdis : Disjoint A B := by
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_union_right.mpr ⟨adj_attach_disjoint C ht S x y hxy,
        adj_attach_disjoint C ht S x w hwx.symm⟩,Finset.disjoint_union_right.mpr ⟨
        adj_attach_disjoint C ht S z y hyz.symm,adj_attach_disjoint C ht S z w hzw⟩⟩
    have hsub : A∪B⊆S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _))
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis,hS] at h
    omega

  /- The endpoint attachments of any four-vertex path in the branch core overlap. -/
  have branch_path_ends_overlap (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) :
      ∃ u∈S, C.Adj x u ∧ C.Adj w u := by
    classical
    let A := S.filter (C.Adj x)
    let B := S.filter (C.Adj y)
    let D := S.filter (C.Adj z)
    let E := S.filter (C.Adj w)
    have hA : 5≤(A∪D).card := pair_attachment_union_five C ht hα S hS hI hg x z hx hz hxz hbx hbz
    have hB : 5≤(B∪E).card := pair_attachment_union_five C ht hα S hS hI hg y w hy hw hyw hby hbw
    by_contra hn
    have hAE : Disjoint A E := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact hn ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    have hdis : Disjoint (A∪D) (B∪E) := by
      apply Finset.disjoint_union_left.mpr
      exact ⟨Finset.disjoint_union_right.mpr ⟨adj_attach_disjoint C ht S x y hxy,hAE⟩,
        Finset.disjoint_union_right.mpr ⟨adj_attach_disjoint C ht S z y hyz.symm,adj_attach_disjoint C ht S z w hzw⟩⟩
    have hsub : (A∪D)∪(B∪E)⊆S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _))
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis,hS] at h
    omega



  /- A four-branch path cannot have a nine-set in its exterior with at
  least six members neighboring an endpoint, and a second exterior vertex
  attaching to at most three of that new nine-set. -/
  have path_swap_obstruction (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w)
      (W : Finset (Fin 21)) (hW : W.card=9) (hWI : C.IsIndepSet (W : Set (Fin 21)))
      (hWS : Disjoint W S)
      (Q : Finset (Fin 21)) (hQW : Q⊆W) (hQ : 6≤Q.card)
      (hQadj : ∀ p∈Q, C.Adj x p ∨ C.Adj w p)
      (v : Fin 21) (hvS : v∉S) (hvW : v∉W) (hvs : (W.filter (C.Adj v)).card≤3) :
      False := by
    classical
    obtain ⟨u,hu, hxu,hwu⟩ := branch_path_ends_overlap C ht hα S hS hI
      (hgate S hS hI) x y z w hx hy hz hw hxz hyw hbx hby hbz hbw hxy hyz hzw
    have huW : u∉W := fun h=>Finset.disjoint_left.mp hWS h hu
    have hun : ∀ p∈Q, ¬C.Adj u p := by
      intro p hp ha
      rcases hQadj p hp with h|h
      · exact (C.isIndepSet_neighborSet_of_triangleFree ht x) hxu h ha.ne ha
      · exact (C.isIndepSet_neighborSet_of_triangleFree ht w) hwu h ha.ne ha
    have hsub : W.filter (C.Adj u)⊆W\Q := by
      intro p hp
      exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun h=>hun p h (mem_filter.mp hp).2⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hQW,hW] at hc
    exact hgate W hW hWI u v huW hvW (fun h=>hvS (h ▸ hu)) (Or.inl ⟨by omega,hvs⟩)

  /- Both possible acyclic failed maximal-matching exterior models
  have exactly eight private leaves and an empty middle leaf class.
  This family lemma uses only the listed partition and adjacency bounds. -/
  have path_two_leaf_cases_impossible (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w)
      (X Z E : Finset (Fin 21))
      (hX : X.card=4)
      (hvar : (Z.card=0 ∧ E.card=4) ∨ (Z.card=3 ∧ E.card=1))
      (hXz : Disjoint X Z) (hXE : Disjoint X E) (hZE : Disjoint Z E)
      (hyL : y∉X∪Z∪E)
      (hW : C.IsIndepSet ((insert y (X∪Z∪E) : Finset (Fin 21)) : Set (Fin 21)))
      (hWS : Disjoint (insert y (X∪Z∪E)) S)
      (hxX : ∀ p∈X,C.Adj x p) (hwE : ∀ p∈E,C.Adj w p)
      (hzW : z∉insert y (X∪Z∪E)) (hwW : w∉insert y (X∪Z∪E))
      (hzsmall : (insert y (X∪Z∪E)).filter (C.Adj z) ⊆insert y Z)
      (hwsmall : (insert y (X∪Z∪E)).filter (C.Adj w)⊆E) : False := by
    classical
    let W := insert y (X∪Z∪E)
    let Q := insert y (X∪E)
    have hyQ : y∉X∪E := fun h=>hyL (by
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_right _ h)
    have hQW : Q⊆W := by
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact mem_insert_self _ _
      · apply mem_insert_of_mem
        rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_right _ h
    have hQc : Q.card=1+X.card+E.card := by
      rw [card_insert_of_notMem hyQ,card_union_of_disjoint hXE]
      omega
    have hWc : W.card=9 := by
      rw [card_insert_of_notMem hyL,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXE,hZE⟩),
        card_union_of_disjoint hXz]
      rcases hvar with ⟨ha,hb⟩|⟨ha,hb⟩ <;> omega
    have hQadj : ∀ p∈Q,C.Adj x p ∨ C.Adj w p := by
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact Or.inl hxy
      · rcases mem_union.mp h with h|h
        · exact Or.inl (hxX p h)
        · exact Or.inr (hwE p h)
    have hQ6 : 6≤Q.card := by rcases hvar with ⟨ha,hb⟩|⟨ha,hb⟩ <;> omega
    rcases hvar with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hzs := card_le_card hzsmall
      have hc := card_insert_le y Z
      exact path_swap_obstruction C ht hα hgate S hS hI x y z w hx hy hz hw hxz hyw hbx hby hbz hbw
        hxy hyz hzw W hWc hW hWS Q hQW hQ6 hQadj z hz hzW (by change (W.filter (C.Adj z)).card≤3; change (W.filter (C.Adj z)).card ≤_ at hzs; omega)
    · have hws := card_le_card hwsmall
      exact path_swap_obstruction C ht hα hgate S hS hI x y z w hx hy hz hw hxz hyw hbx hby hbz hbw
        hxy hyz hzw W hWc hW hWS Q hQW hQ6 hQadj w hw hwW (by change (W.filter (C.Adj w)).card≤3; change (W.filter (C.Adj w)).card≤_ at hws; omega)

  let code (e : Fin 6) : Nat := ![0,1,3,7,12,13] e

  let core (e : Fin 6) (i j : Fin 4) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    (code e).testBit (if u=0 then v-1 else if u=1 then v+1 else 5)

  let need (e : Fin 6) : Fin 4→Nat :=
    ![![2,2,2,2],![1,1,2,2],![0,1,1,2],![0,1,1,1],![1,1,1,1],![0,0,1,1]] e

  let eligible (e : Fin 6) (a b c d : Fin 9) : Bool :=
    decide (a.val+b.val+c.val+d.val≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val) &&
    decide (need e 2≤c.val) && decide (need e 3≤d.val)

  let prefixOK (e : Fin 6) (a b : Fin 9) : Bool :=
    decide (a.val+b.val+need e 2+need e 3≤8) &&
    decide (need e 0≤a.val) && decide (need e 1≤b.val)

  have prefix_of_eligible (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) :
      prefixOK e a b=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
    rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
    exact ⟨⟨by omega,h1⟩,h2⟩

  let edge (e : Fin 6) (a b c d : Fin 9) (i j : Fin 12) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u=0 then decide (v<4+a.val)
    else if u=1 then decide (4+a.val≤v ∧ v<4+a.val+b.val)
    else if u=2 then decide (4+a.val+b.val≤v ∧ v<4+a.val+b.val+c.val)
    else if u=3 then decide (4+a.val+b.val+c.val≤v ∧ v<4+a.val+b.val+c.val+d.val)
    else
      let s := 4+a.val+b.val+c.val+d.val
      decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

  let decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 2 / 16^i % 16)

  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let exceptional (e : Fin 6) (a b c d : Fin 9) : Prop :=
    e.val=5 ∧ ((a.val=0 ∧ b.val=0 ∧ c.val=4 ∧ d.val=4) ∨
      (a.val=0 ∧ b.val=3 ∧ c.val=1 ∧ d.val=4) ∨
      (a.val=3 ∧ b.val=0 ∧ c.val=4 ∧ d.val=1))

  letI instExceptional (e : Fin 6) (a b c d : Fin 9) : Decidable (exceptional e a b c d) := by unfold exceptional; infer_instance

  let good (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Prop :=
    if n%2=0 then
      Function.Injective (fun i : Fin 11 => decode n i.val) ∧
      ∀ i j : Fin 11, edge e a b c d (decode n i.val) (decode n j.val)=true → mask i j=true
    else exceptional e a b c d

  letI instGood (e : Fin 6) (a b c d : Fin 9) (n : Nat) : Decidable (good e a b c d n) := by unfold good; infer_instance


  have complete (e : Fin 6) (a b c d : Fin 9) (h : eligible e a b c d=true) : ∃ n, good e a b c d n := by
    fin_cases e
    · exact closed_core_0 a b c d h
    · exact closed_core_1 a b c d h
    · exact closed_core_2 a b c d h
    · exact closed_core_3 a b c d h
    · exact closed_core_4 a b c d h
    · exact closed_core_5 a b c d h

  let pairBit (i j : Fin 4) : Fin 6 :=
    Fin.ofNat 6 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5)

  let rawCore (e : Fin 64) (i j : Fin 4) : Bool :=
    if i=j then false else e.val.testBit (pairBit i j).val

  let rawEncode (p : Fin 6→Bool) : Fin 64 :=
    Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))

  have raw_encode_spec (p : Fin 6→Bool) (i : Fin 6) :
      (rawEncode p).val.testBit i.val=p i := by decide +revert

  let coreReorder (r : Fin 64) : Nat :=
    ![1824,1825,1729,1826,1249,1442,962,1827,1609,1802,1682,1830,1828,1829,1733,1830,1129,1418,1444,1445,1178,1446,1253,1446,458,1803,1613,1830,1133,1446,1735,1830,625,964,914,965,794,869,966,966,434,461,1683,1830,629,1831,966,1830,314,365,245,1447,1179,1446,966,1446,462,462,462,1830,462,1446,966,1830] r

  let perm (r : Fin 64) (i : Fin 4) : Fin 4 :=
    Fin.ofNat 4 (coreReorder r / 8 / 4^i.val)

  let kind (r : Fin 64) : Nat := coreReorder r % 8

  have perm_inj (r : Fin 64) : Function.Injective (perm r) := by decide +revert

  have checked_code (r : Fin 64) :
      if kind r<6 then
        ∀ i j : Fin 4, rawCore r (perm r i) (perm r j)=core (Fin.ofNat 6 (kind r)) i j
      else if kind r=6 then
        rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 0) (perm r 2)=true ∧
        rawCore r (perm r 1) (perm r 2)=true
      else
        rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 1) (perm r 2)=true ∧
        rawCore r (perm r 2) (perm r 3)=true ∧ rawCore r (perm r 3) (perm r 0)=true := checked_code_closed r

  have raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 4 ↪ Fin 21) :
      ∃ r : Fin 64, ∀ i j : Fin 4, rawCore r i j=true ↔ C.Adj (x i) (x j) := by
    classical
    let p : Fin 6→Bool := ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),
      decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
    refine ⟨rawEncode p,?_⟩
    intro i j
    have he : rawCore (rawEncode p) i j = if i=j then false else p (pairBit i j) := by
      unfold rawCore
      rw [raw_encode_spec]
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [p,pairBit,Fin.ofNat] <;> exact adj_comm C _ _

  have choose_centres_four (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (h : (T.filter (branch C T)).card=4) :
      ∃ x : Fin 4 ↪ Fin 21,
        (∀ i, x i∈T ∧ branch C T (x i)) ∧
        ∀ w∈T, (∀ i,w≠x i) → ¬branch C T w := by
    classical
    let B := T.filter (branch C T)
    let E : Fin 4 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; exact h.symm)
    let x : Fin 4 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨x,?_,?_⟩
    · intro i
      exact mem_filter.mp (E i).property
    · intro w hw hne hb
      let v : B := ⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
      have he := E.apply_symm_apply v
      exact hne (E.symm v) (congrArg Subtype.val he.symm)

  have canonical_centres (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=4) :
      let T := (univ : Finset (Fin 21))\S
      ∃ x : Fin 4 ↪ Fin 21, ∃ e : Fin 6,
        (∀ i, x i∈T ∧ branch C T (x i)) ∧
        (∀ w∈T, (∀ i,w≠x i) → ¬branch C T w) ∧
        ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j) := by
    classical
    dsimp
    let T := (univ : Finset (Fin 21))\S
    obtain ⟨x,hx,hn⟩:=choose_centres_four C T h
    obtain ⟨r,hr⟩:=raw_exists C x
    let y : Fin 4 ↪ Fin 21 := ⟨x ∘ perm r,x.injective.comp (perm_inj r)⟩
    have hy (i : Fin 4) : y i∈T ∧ branch C T (y i) := hx (perm r i)
    have hyn (i : Fin 4) : y i∉S := (mem_sdiff.mp (hy i).1).2
    have hsucc : ∀ j : Fin 4, ∃ i, perm r i=j :=
      Finite.surjective_of_injective (perm_inj r)
    have hcert := checked_code r
    split at hcert
    · refine ⟨y,Fin.ofNat 6 (kind r),hy,?_,?_⟩
      · intro v hv hne
        apply hn v hv
        intro j
        obtain ⟨i,hi⟩:=hsucc j
        exact fun he=>hne i (by change v=x (perm r i); rw [hi]; exact he)
      · intro i j
        rw [←hcert i j]
        exact hr _ _
    · split at hcert
      · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (y 0))
          ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
          (y.injective.ne (by decide)) ((hr _ _).mp hcert.2.2)).elim
      · exact (no_branch_square C ht hα S hS hI hg (y 0) (y 1) (y 2) (y 3)
          (hyn 0) (hyn 1) (hyn 2) (hyn 3) (y.injective.ne (by decide)) (y.injective.ne (by decide))
          (hy 0).2 (hy 1).2 (hy 2).2 (hy 3).2 ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
          ((hr _ _).mp hcert.2.2.1) ((hr _ _).mp hcert.2.2.2)).elim



  have partition (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
      (x : Fin 4 ↪ Fin 21)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 4 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 4 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3)
    have hU (w : Fin 21) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
      refine ⟨(mem_sdiff.mp hw).1,?_⟩
      intro i h
      exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    have hL (i : Fin 4) (w : Fin 21) (hw : w∈L i) :
        w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
    change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro w hwi hwj
      have hw := hU w (hL i w hwi).1
      exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
        (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
    · intro w hw v hv hadj
      have hex : ∃ i : Fin 4, w∈L i := by
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · exact ⟨0,h⟩
            · exact ⟨1,h⟩
          · exact ⟨2,h⟩
        · exact ⟨3,h⟩
      obtain ⟨i,hi⟩:=hex
      have hh := hU w (hL i w hi).1
      exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
        (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
    · intro w hw i hadj
      have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
      apply (mem_sdiff.mp hw).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hh))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hh))
      · exact mem_union_left _ (mem_union_right _ hh)
      · exact mem_union_right _ hh
    · intro w y z hw hy hz hwy hwz
      have hh := hU w (mem_sdiff.mp hw).1
      exact no_branch C T w y z (hn w hh.1 hh.2)
        (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz



  have indexed (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
      (x : Fin 4 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 6) (hc : ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j)) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 4 => U.filter (C.Adj (x i))
      ∃ a b c d : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧
          eligible e a b c d=true ∧
          ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → edge e a b c d i j=true := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 4 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=4 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=8 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 4) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=8-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card ≤ 8 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 9 := ⟨(L 0).card,by omega⟩
    let b : Fin 9 := ⟨(L 1).card,by omega⟩
    let c : Fin 9 := ⟨(L 2).card,by omega⟩
    let d : Fin 9 := ⟨(L 3).card,by omega⟩
    have hdeg (i : Fin 4) :
        2 ≤ (L i).card+((univ : Finset (Fin 4)).filter (fun j=>core e i j=true)).card := by
      let D := (univ : Finset (Fin 4)).filter (fun j=>core e i j=true)
      have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
        intro u hu
        obtain ⟨huT,ha⟩:=mem_filter.mp hu
        by_cases h : u∈B
        · obtain ⟨j,_,rfl⟩:=mem_image.mp h
          exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
      obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
      have hpair : ({v,w}:Finset (Fin 21))⊆T.filter (C.Adj (x i)) := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨hv,hiav⟩
        · exact mem_filter.mpr ⟨hw,hiaw⟩
      have h2:=card_le_card hpair
      rw [card_insert_of_notMem (by simp [hn]),card_singleton] at h2
      have h3:=card_le_card hsub
      have h4:=card_union_le (L i) (D.image x)
      rw [card_image_of_injective _ x.injective] at h4
      exact h2.trans (h3.trans h4)
    have hcard : ∀ (e : Fin 6) (i : Fin 4) (n : Fin 9),
        2≤n.val+((univ : Finset (Fin 4)).filter (fun j=>core e i j=true)).card →
        need e i≤n.val := by decide
    have hel : eligible e a b c d=true := by
      simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨hsum,hcard e 0 a (hdeg 0)⟩,hcard e 1 b (hdeg 1)⟩,hcard e 2 c (hdeg 2)⟩,hcard e 3 d (hdeg 3)⟩
    obtain ⟨r,hrn,hr,hord⟩:=pair_order C R hm
    have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
    have hrmem (u : Fin 21) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 21) : u∈B ↔ ∃ i : Fin 4, x i=u := by simp [B]
    have hUB (u : Fin 21) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 4) (u : Fin 21) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hu))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
      · exact mem_union_left _ (mem_union_right _ hu)
      · exact mem_union_right _ hu
    let p := [x 0,x 1,x 2,x 3]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let l := p3++r
    have hp : p.length=4 := rfl
    have hp0 : p0.length=4+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=4+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=4+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=4+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hl : l.length=12 := by
      simp only [l,List.length_append,hp3,hrl,hR,hV,a,b,c,d]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 4)≠1 by decide),
        x.injective.ne (show (0:Fin 4)≠2 by decide),x.injective.ne (show (1:Fin 4)≠2 by decide),x.injective.ne (show (0:Fin 4)≠3 by decide),x.injective.ne (show (1:Fin 4)≠3 by decide),x.injective.ne (show (2:Fin 4)≠3 by decide)]
    have hpmem (u : Fin 21) (hu : u∈p) : u∈B := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl  <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have pL (i : Fin 4) (u : Fin 21) (hu : u∈p) (v : Fin 21) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
    have LL (i j : Fin 4) (hne : i≠j) (u : Fin 21) (hu : u∈(L i).toList)
        (v : Fin 21) (hv : v∈(L j).toList) : u≠v := by
      intro h
      exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
    have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
    have hp1n : p1.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp0n,(L 1).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · exact pL 1 u h v hv
      · exact LL 0 1 (by decide) u h v hv
    have hp2n : p2.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp1n,(L 2).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · exact pL 2 u h v hv
        · exact LL 0 2 (by decide) u h v hv
      · exact LL 1 2 (by decide) u h v hv
    have hp3n : p3.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp2n,(L 3).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact pL 3 u h v hv
          · exact LL 0 3 (by decide) u h v hv
        · exact LL 1 3 (by decide) u h v hv
      · exact LL 2 3 (by decide) u h v hv
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp3n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
            · exact hLR 0 u (mem_toList.mp h) hvr
          · exact hLR 1 u (mem_toList.mp h) hvr
        · exact hLR 2 u (mem_toList.mp h) hvr
      · exact hLR 3 u (mem_toList.mp h) hvr
    let g : Fin 12 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 12) (hi : i.val < 4) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 12) (h0 : 4 ≤ i.val) (h1 : i.val < 4+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 12) (h0 : 4+a.val ≤ i.val) (h1 : i.val < 4+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 12) (h0 : 4+a.val+b.val ≤ i.val) (h1 : i.val < 4+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 12) (h0 : 4+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 4+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p3.length+r.length := List.length_append
    have hrl' : r.length=12-(4+a.val+b.val+c.val+d.val) := by omega
    have gR (i : Fin 12) (h0 : 4+a.val+b.val+c.val+d.val ≤ i.val) :
        g i=r[i.val-(4+a.val+b.val+c.val+d.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p3.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 12) (h0 : 4+a.val+b.val+c.val+d.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 12) (hi : 4 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 4+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 4+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 4+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 4+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    refine ⟨a,b,c,d,rfl,rfl,rfl,rfl,hel,g,?_⟩
    have symm : ∀ i j : Fin 12, edge e a b c d i j=edge e a b c d j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 12, i < j → C.Adj (g i) (g j) → edge e a b c d i j=true by
      intro i j hadj
      rcases lt_trichotomy i j with hi|rfl|hj
      · exact hh i j hi hadj
      · exact (hadj.ne rfl).elim
      · rw [symm]
        exact hh j i hj hadj.symm
    intro i j hij ha
    have hv : i.val < j.val := hij
    have hne : i≠j := ne_of_lt hij
    simp only [edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj : j.val < 4
    · rw [if_pos hj]
      have hi : i.val < 4 := by omega
      rw [g0 i hi,g0 j hj] at ha
      have hfi : Fin.ofNat 4 i.val = (⟨i.val,hi⟩ : Fin 4) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 4 j.val = (⟨j.val,hj⟩ : Fin 4) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr ha
    rw [if_neg hj]
    by_cases hi : i.val < 4
    · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
      have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
      have f0 (k : Fin 4) (h : g j∈L k) (u : Fin 4) (hu : g j∈L u) : k=u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis k u hne) h hu
      by_cases h0 : j.val < 4+a.val
      · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
        have eq0 := congrArg Fin.val he
        change i.val=0 at eq0
        simp [eq0,h0]
      by_cases h1 : j.val < 4+a.val+b.val
      · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
        have eq1 := congrArg Fin.val he
        change i.val=1 at eq1
        simp [eq1,h0,h1]
        omega
      by_cases h2 : j.val < 4+a.val+b.val+c.val
      · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
        have eq2 := congrArg Fin.val he
        change i.val=2 at eq2
        simp [eq2,h0,h1,h2]
        omega
      by_cases h3 : j.val < 4+a.val+b.val+c.val+d.val
      · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
        have eq3 := congrArg Fin.val he
        change i.val=3 at eq3
        simp [eq3,h0,h1,h2,h3]
        omega
      · exact (hres _ (gRm j (by omega)) _ had).elim
    have hji : 4 ≤ j.val := by omega
    have hi3 : 4 ≤ i.val := by omega
    have hiR : 4+a.val+b.val+c.val+d.val ≤ i.val := by
      by_contra hh
      by_cases u : i.val < 4+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 u)))) _ (gU j hji) ha
      by_cases v : i.val < 4+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) v)))) _ (gU j hji) ha
      by_cases w : i.val < 4+a.val+b.val+c.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) w))) _ (gU j hji) ha
      exact hleaf _ (mem_union_right _ (gL3 i (by omega) (by omega))) _ (gU j hji) ha
    have hjR : 4+a.val+b.val+c.val+d.val ≤ j.val := by omega
    have ha' := ha
    rw [gR i hiR,gR j hjR] at ha'
    have hpair := hord _ _ _ _ ha' 
    simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,hiR,hjR,hpair]



  have path_elim (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x : Fin 4 ↪ Fin 21)
      (hx : ∀ i, x i∈(univ : Finset (Fin 21))\S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hn : ∀ w∈(univ : Finset (Fin 21))\S, (∀ i,w≠x i) → ¬branch C ((univ : Finset (Fin 21))\S) w)
      (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
      (hxy : C.Adj (x i) (x j)) (hyz : C.Adj (x j) (x k)) (hzw : C.Adj (x k) (x l))
      (hi : ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x i))).card=4)
      (hj : ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x j))).card=0)
      (hvar : let Z := ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x k))).card
        let E := ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x l))).card
        (Z=0 ∧ E=4) ∨ (Z=3 ∧ E=1)) : False := by
    classical
    let T := (univ : Finset (Fin 21))\S
    let B := univ.image x
    let U := T\B
    let L := fun t : Fin 4 => U.filter (C.Adj (x t))
    let V := L 0∪L 1∪L 2∪L 3
    let W := insert (x j) (L i∪L k∪L l)
    obtain ⟨hd,hl,_,_⟩:=partition C T x (fun i=>(hx i).1) hn
    change (∀ a b : Fin 4,a≠b → Disjoint (L a) (L b)) at hd
    change (∀ a∈V,∀ b∈U,¬C.Adj a b) at hl
    change (L i).card=4 at hi
    change (L j).card=0 at hj
    have hLV (t : Fin 4) : L t⊆V := by
      fin_cases t
      · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
      · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_right
    have hLU (t : Fin 4) : L t⊆U := filter_subset _ _
    have hUV : L i∪L k∪L l⊆U := union_subset (union_subset (hLU i) (hLU k)) (hLU l)
    have hVV : L i∪L k∪L l⊆V := union_subset (union_subset (hLV i) (hLV k)) (hLV l)
    have hnot (t : Fin 4) : x t∉U := by
      intro h
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨t,mem_univ _,rfl⟩)
    have hLempty : L j=∅ := card_eq_zero.mp hj
    have hyN (p : Fin 21) (hp : p∈U) : ¬C.Adj (x j) p := by
      intro ha
      have hh : p∈L j := mem_filter.mpr ⟨hp,ha⟩
      simp [hLempty] at hh
    have hWI : C.IsIndepSet (W : Set (Fin 21)) := by
      intro a ha b hb hne hab
      change a∈W at ha
      change b∈W at hb
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact hne rfl
      · exact hyN _ (hUV hb) hab
      · exact hyN _ (hUV ha) hab.symm
      · exact hl _ (hVV ha) _ (hUV hb) hab
    have hWS : Disjoint W S := by
      apply Finset.disjoint_left.mpr
      intro a ha hs
      rcases mem_insert.mp ha with rfl|ha
      · exact (mem_sdiff.mp (hx j).1).2 hs
      · exact (mem_sdiff.mp (mem_sdiff.mp (hUV ha)).1).2 hs
    have hWnot (t : Fin 4) (htj : t≠j) : x t∉W := by
      intro h
      rcases mem_insert.mp h with hh|hh
      · exact htj (x.injective hh)
      · exact hnot t (hUV hh)
    have hnotjl : ¬C.Adj (x j) (x l) := (C.isIndepSet_neighborSet_of_triangleFree ht (x k))
      hyz.symm hzw (x.injective.ne hjl)
    have hZ : W.filter (C.Adj (x k))⊆insert (x j) (L k) := by
      intro p hp
      obtain ⟨hp,had⟩:=mem_filter.mp hp
      rcases mem_insert.mp hp with rfl|hp
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hUV hp,had⟩)
    have hE : W.filter (C.Adj (x l))⊆L l := by
      intro p hp
      obtain ⟨hp,had⟩:=mem_filter.mp hp
      rcases mem_insert.mp hp with rfl|hp
      · exact (hnotjl had.symm).elim
      · exact mem_filter.mpr ⟨hUV hp,had⟩
    have hSnot (t : Fin 4) : x t∉S := (mem_sdiff.mp (hx t).1).2
    exact path_two_leaf_cases_impossible C ht hα hgate S hS hI
      (x i) (x j) (x k) (x l) (hSnot i) (hSnot j) (hSnot k) (hSnot l)
      (x.injective.ne hik) (x.injective.ne hjl)
      (hx i).2 (hx j).2 (hx k).2 (hx l).2 hxy hyz hzw
      (L i) (L k) (L l) hi hvar (hd i k hik) (hd i l hil) (hd k l hkl)
      (fun h=>hnot j (hUV h)) hWI hWS
      (fun p hp=>(mem_filter.mp hp).2) (fun p hp=>(mem_filter.mp hp).2)
      (hWnot k hjk.symm) (hWnot l hjl.symm) hZ hE

  have exception_elim (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x : Fin 4 ↪ Fin 21)
      (hx : ∀ i, x i∈(univ : Finset (Fin 21))\S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hn : ∀ w∈(univ : Finset (Fin 21))\S, (∀ i,w≠x i) → ¬branch C ((univ : Finset (Fin 21))\S) w)
      (e : Fin 6) (hc : ∀ i j : Fin 4, core e i j=true ↔ C.Adj (x i) (x j))
      (a b c d : Fin 9)
      (ha : a.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 0))).card)
      (hb : b.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 1))).card)
      (hd : c.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 2))).card)
      (hf : d.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 3))).card)
      (he : exceptional e a b c d) : False := by
    obtain ⟨he,h⟩:=he
    have hE : e=5 := Fin.ext he
    subst e
    rcases h with ⟨ha',hb',hd',hf'⟩|⟨ha',hb',hd',hf'⟩|⟨ha',hb',hd',hf'⟩
    · exact path_elim C ht hα hgate S hS hI x hx hn 3 0 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((hc 3 0).mp path_edges_closed.1) ((hc 0 1).mp path_edges_closed.2.1) ((hc 1 2).mp path_edges_closed.2.2.1)
        (hf.symm.trans hf') (ha.symm.trans ha') (Or.inl ⟨hb.symm.trans hb',hd.symm.trans hd'⟩)
    · exact path_elim C ht hα hgate S hS hI x hx hn 3 0 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((hc 3 0).mp path_edges_closed.1) ((hc 0 1).mp path_edges_closed.2.1) ((hc 1 2).mp path_edges_closed.2.2.1)
        (hf.symm.trans hf') (ha.symm.trans ha') (Or.inr ⟨hb.symm.trans hb',hd.symm.trans hd'⟩)
    · exact path_elim C ht hα hgate S hS hI x hx hn 2 1 0 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((hc 2 1).mp path_edges_closed.2.2.2.1) ((hc 1 0).mp path_edges_closed.2.2.2.2.1) ((hc 0 3).mp path_edges_closed.2.2.2.2.2)
        (hd.symm.trans hd') (hb.symm.trans hb') (Or.inr ⟨ha.symm.trans ha',hf.symm.trans hf'⟩)

  have four_branches (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=4) :
      target ⊑ Cᶜ := by
    classical
    let T := (univ : Finset (Fin 21))\S
    have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
    obtain ⟨x,e,hx,hn,hc⟩:=canonical_centres C ht hα S hS hI (hgate S hS hI) hB
    obtain ⟨a,b,c,d,ha,hb,hd,hf,hel,g,hs⟩:=indexed C T hT x hx hn e hc
    obtain ⟨n,hcert⟩:=complete e a b c d hel
    unfold good at hcert
    split at hcert
    · obtain ⟨hi,hm⟩:=hcert
      let f (i : Fin 11) := g (decode n i.val)
      have hf' : Function.Injective f := g.injective.comp hi
      refine ⟨⟨⟨f,?_⟩,hf'⟩⟩
      intro i j hij
      refine (compl_adj C _ _).mpr ⟨fun hh=>hij.1 (hf' hh),?_⟩
      intro hadj
      exact Bool.noConfusion (hij.2.symm.trans (hm i j (hs _ _ hadj)))
    · exact (exception_elim C ht hα hgate S hS hI x hx hn e hc a b c d ha hb hd hf hcert).elim

  classical
  have hall : allNoGate C := by
    intro S hS hi a b ha hb hab hg
    apply hgate S a b hS hi ha hb hab
    unfold graphGate gate at hg
    simpa only [decide_eq_false_iff_not] using hg
  apply four_branches C ht hα hall S hS hI
  let T := (univ : Finset (Fin 21)) \ S
  have hEq : T.filter (branch C T) =
      T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.branch_count_eq]
    <;> (ext v; simp [branch])
  change (T.filter (branch C T)).card=4
  rw [hEq]
  exact hB

/- Minimum number of exterior branches exactly five. -/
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
      5≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    (∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=5)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

/- Every independent nine-set leaves at least six exterior branches. -/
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
      6≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha he hdeg hgate hmin
  by_cases hfour : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=4)
  · obtain ⟨S,hS,hI,hB⟩:=hfour
    exact four_branch_gate C ht ha hgate S hS hI hB
  have h5 (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21))) :
      let T := (univ : Finset (Fin 21)) \ S
      5≤((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card) := by
    have hh := hmin S hS hI
    dsimp at hh ⊢
    by_contra h
    exact hfour ⟨S,hS,hI,by dsimp; omega⟩
  by_cases hfive : ∃ S : Finset (Fin 21), S.card=9 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧
      (let T := (univ : Finset (Fin 21)) \ S
       ((T.filter (fun a=>2≤(T.filter (C.Adj a)).card)).card)=5)
  · exact h1 C ht hd ha he hdeg hgate h5 hfive
  · apply h2 C ht hd ha he hdeg hgate
    intro S hS hI
    have hh := h5 S hS hI
    dsimp at hh ⊢
    by_contra h
    exact hfive ⟨S,hS,hI,by dsimp; omega⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
