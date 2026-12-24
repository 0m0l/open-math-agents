import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Independent seven-set and three singleton attachments. Hall exchange
forces distinct singleton labels and the overlap-edge condition. A fourth
vertex attaches to one or two points; the sole excluded star has degree five.
The normalized finite models all have explicit kernel-checked embeddings. -/
open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem certificate_rows :
  let pairBit (i j : Fin 4) : Fin 6 :=
    Fin.ofNat 6 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5)
  
  let core (e : Fin 64) (i j : Fin 4) : Bool :=
    if i=j then false else e.val.testBit (pairBit i j).val
  
  let cnt (a : Fin 8) : Nat := ((univ : Finset (Fin 3)).filter (fun i=>a.val.testBit i.val=true)).card
  
  let eligible (e : Fin 64) (a : Fin 8) (b : Fin 3) : Prop :=
    1≤cnt a+b.val ∧ cnt a+b.val≤2 ∧
    (cnt a+b.val=1 → a.val=0) ∧
    (∀ i : Fin 3, a.val.testBit i.val=true → core e (Fin.ofNat 4 i.val) 3=false) ∧
    (∀ i j : Fin 3, i≠j → a.val.testBit i.val=true → a.val.testBit j.val=true →
      core e (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)=true) ∧
    (∀ i j k : Fin 4, ¬ (core e i j=true ∧ core e i k=true ∧ core e j k=true)) ∧
    (cnt a+b.val=2 → ¬(core e 0 3=true ∧ core e 1 3=true ∧ core e 2 3=true))
  
  
  let edge (e : Fin 64) (a : Fin 8) (b : Fin 3) (i j : Fin 11) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u<3 then decide (v=4+u)
    else if u=3 then
      if v<7 then a.val.testBit (v-4)
      else decide (v<7+b.val)
    else false
  
  let decode (n : Nat) (i : Fin 11) : Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  
  let good (e : Fin 64) (a : Fin 8) (b : Fin 3) (n : Nat) : Prop :=
      Function.Injective (decode n) ∧ ∀ i j : Fin 11, edge e a b (decode n i) (decode n j)=true → mask i j=true
  
  
  let row0_1 : Array Nat := #[11649887126800,11649887126800,11649886012960,11649887130625,11649600800560,11649603032065,11649317823490,11648880497665,11649884902945,11649887126800,11649886012960,0,11649596868400,11648879371780,11648880481540,0,11649599690545,11649603028240,11649882080800,11648594163460,11649600800560,0,11648596382980,0,11649032611090,11648880493840,11648880477460,0,11648596378900,0,11648880481540,0,11649314481970,11649883194640,11649317815840,11648310064900,11649316702000,11648311174660,0,0,11649032607265,11648024852245,11648879380000,0,11648311166500,11648879371780,0,0,11649031493425,11648025962005,11648025957925,11648594163460,11648594167600,0,0,0,0,0,0,0,0,0,0,0]
  let row0_2 : Array Nat := #[11417386256755,11649599096080,11649313883680,11648880497665,11418326878000,11416384010500,11343654779140,11648880497665,11649028675105,11648880493840,11648879380000,0,11636712163120,11648879371780,11648880481540,0,11418325767985,11416098797845,11639715809335,11558117270530,11418326878000,0,11639715809335,0,11270640335125,11648880493840,11648880477460,0,11639430666295,0,11648880481540,0,11345311328050,11639983196215,11343084353830,11558402479105,11345313548080,11639983196215,0,0,11270355122470,11558402475280,11648879380000,0,11635134720055,11648879371780,0,0,11272299108145,11639965440055,11635402106935,11648878257685,0,0,0,0,0,0,0,0,0,0,0,0]
  let row1_1 : Array Nat := #[11649600811075,11649603028240,11649317815840,11490268698625,0,0,0,0,11648022042145,11648880493840,11648879380000,0,0,0,0,0,11649595758385,11649603028240,11648594151220,11648594163460,0,0,0,0,11648596395280,11648596395280,11644528912405,0,0,0,0,0,11649310549810,11648594151220,11649317815840,11648310064900,0,0,0,0,11648311182880,11643726751765,11648311182880,0,0,0,0,0,11649031493425,11648594151220,11648310052660,11648594151220,0,0,0,0,0,0,0,0,0,0,0,0]
  let row2_1 : Array Nat := #[11649599697235,11645303998480,11648307250720,11648880497665,11649596868400,11649603032065,11648596399105,11648596399105,11649032607265,11490537130000,11649886012960,0,11649596868400,11644564494340,11644546738180,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11649026451250,11648593041205,11648025974305,11644011964420,11649316702000,11648593041205,0,0,11649032607265,11648024852245,11648025974305,0,11648024844085,11648593041205,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row3_0 : Array Nat := #[0,11649080715010,0,11649080715010,0,0,0,0,0,11649348036370,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11649310549810,0,11648841565990,0,0,0,0,0,11648823809830,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row4_1 : Array Nat := #[11649314484835,11648592463120,11645018851360,11649887130625,11649312769840,11648311190530,11649317823490,11648311190530,11644733642785,11649887126800,11490804451360,0,11649596868400,11644564494340,11644546738180,0,11649027561265,11648025978130,11648307832630,11644297107460,11649600800560,0,11648307832630,0,11649032611090,11648025978130,11644528912405,0,11648023734070,0,11648307832630,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row5_0 : Array Nat := #[0,0,11649081825025,11649081825025,0,0,0,0,0,0,11649616467745,0,0,0,0,0,0,0,11649595758385,11648859391765,0,0,0,0,0,0,11648823879445,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let row6_0 : Array Nat := #[0,0,0,0,0,0,0,0,11649350256400,11649350256400,11649617577760,0,11649596868400,11648859461380,11648841705220,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  (∀ e : Fin 64, eligible e 0 1 → good e 0 1 (row0_1[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 0 2 → good e 0 2 (row0_2[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 1 1 → good e 1 1 (row1_1[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 2 1 → good e 2 1 (row2_1[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 3 0 → good e 3 0 (row3_0[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 4 1 → good e 4 1 (row4_1[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 5 0 → good e 5 0 (row5_0[e.val]!)) ∧
  (∀ e : Fin 64, eligible e 6 0 → good e 6 0 (row6_0[e.val]!)) := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem closed_complete :
  let pairBit (i j : Fin 4) : Fin 6 :=
    Fin.ofNat 6 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5)
  
  let core (e : Fin 64) (i j : Fin 4) : Bool :=
    if i=j then false else e.val.testBit (pairBit i j).val
  
  let cnt (a : Fin 8) : Nat := ((univ : Finset (Fin 3)).filter (fun i=>a.val.testBit i.val=true)).card
  
  let eligible (e : Fin 64) (a : Fin 8) (b : Fin 3) : Prop :=
    1≤cnt a+b.val ∧ cnt a+b.val≤2 ∧
    (cnt a+b.val=1 → a.val=0) ∧
    (∀ i : Fin 3, a.val.testBit i.val=true → core e (Fin.ofNat 4 i.val) 3=false) ∧
    (∀ i j : Fin 3, i≠j → a.val.testBit i.val=true → a.val.testBit j.val=true →
      core e (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)=true) ∧
    (∀ i j k : Fin 4, ¬ (core e i j=true ∧ core e i k=true ∧ core e j k=true)) ∧
    (cnt a+b.val=2 → ¬(core e 0 3=true ∧ core e 1 3=true ∧ core e 2 3=true))
  
  
  let edge (e : Fin 64) (a : Fin 8) (b : Fin 3) (i j : Fin 11) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u<3 then decide (v=4+u)
    else if u=3 then
      if v<7 then a.val.testBit (v-4)
      else decide (v<7+b.val)
    else false
  
  let decode (n : Nat) (i : Fin 11) : Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
  
  let good (e : Fin 64) (a : Fin 8) (b : Fin 3) (n : Nat) : Prop :=
      Function.Injective (decode n) ∧ ∀ i j : Fin 11, edge e a b (decode n i) (decode n j)=true → mask i j=true
  
  
  ∀ e : Fin 64, ∀ a : Fin 8, ∀ b : Fin 3, eligible e a b → ∃ n, good e a b n := by
  intro pairBit core cnt eligible edge decode mask good e a b h
  fin_cases a <;> fin_cases b
  all_goals try
    exfalso
    revert h e
    decide +revert
  · exact ⟨_,certificate_rows.1 e h⟩
  · exact ⟨_,certificate_rows.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.2.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.2.2.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.2.2.2.2.1 e h⟩
  · exact ⟨_,certificate_rows.2.2.2.2.2.2.2 e h⟩

theorem closed_raw_encode :
  let rawEncode (p : Fin 6→Bool) : Fin 64 :=
    Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))
  
  ∀ (p : Fin 6→Bool) (i : Fin 6), (rawEncode p).val.testBit i.val=p i := by decide

theorem closed_low_encode :
  let lowEncode (p : Fin 3→Bool) : Fin 8 :=
    Fin.ofNat 8 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0))
  
  ∀ (p : Fin 3→Bool) (i : Fin 3), (lowEncode p).val.testBit i.val=p i := by decide

theorem closed_cnt_zero : ∀ a : Fin 8, (∀ i : Fin 3, a.val.testBit i.val=false) → a.val=0 := by decide

open scoped Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem gate_embeds (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card ≤ 7)
    (S : Finset (Fin 21)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (x : Fin 4 ↪ Fin 21) (hx : ∀ i,x i∉S)
    (h1 : ∀ i : Fin 3,(S.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1)
    (h2 : 1 ≤ (S.filter (C.Adj (x 3))).card ∧ (S.filter (C.Adj (x 3))).card ≤ 2)
    (hstar : (S.filter (C.Adj (x 3))).card=2 →
      ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3))) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  let pairBit (i j : Fin 4) : Fin 6 :=
    Fin.ofNat 6 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+1 else 5)

  let core (e : Fin 64) (i j : Fin 4) : Bool :=
    if i=j then false else e.val.testBit (pairBit i j).val

  let cnt (a : Fin 8) : Nat := ((univ : Finset (Fin 3)).filter (fun i=>a.val.testBit i.val=true)).card

  let eligible (e : Fin 64) (a : Fin 8) (b : Fin 3) : Prop :=
    1≤cnt a+b.val ∧ cnt a+b.val≤2 ∧
    (cnt a+b.val=1 → a.val=0) ∧
    (∀ i : Fin 3, a.val.testBit i.val=true → core e (Fin.ofNat 4 i.val) 3=false) ∧
    (∀ i j : Fin 3, i≠j → a.val.testBit i.val=true → a.val.testBit j.val=true →
      core e (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)=true) ∧
    (∀ i j k : Fin 4, ¬ (core e i j=true ∧ core e i k=true ∧ core e j k=true)) ∧
    (cnt a+b.val=2 → ¬(core e 0 3=true ∧ core e 1 3=true ∧ core e 2 3=true))

  letI instEligible (e : Fin 64) (a : Fin 8) (b : Fin 3) : Decidable (eligible e a b) := by unfold eligible cnt; infer_instance

  let edge (e : Fin 64) (a : Fin 8) (b : Fin 3) (i j : Fin 11) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<4 then core e (Fin.ofNat 4 u) (Fin.ofNat 4 v)
    else if u<3 then decide (v=4+u)
    else if u=3 then
      if v<7 then a.val.testBit (v-4)
      else decide (v<7+b.val)
    else false

  let decode (n : Nat) (i : Fin 11) : Fin 11 := Fin.ofNat 11 (n/16^i.val%16)
  let mask (i j : Fin 11) : Bool :=
    (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

  let good (e : Fin 64) (a : Fin 8) (b : Fin 3) (n : Nat) : Prop :=
      Function.Injective (decode n) ∧ ∀ i j : Fin 11, edge e a b (decode n i) (decode n j)=true → mask i j=true

  letI instGood (e : Fin 64) (a : Fin 8) (b : Fin 3) (n : Nat) : Decidable (good e a b n) := by unfold good; infer_instance

  have complete (e : Fin 64) (a : Fin 8) (b : Fin 3) (h : eligible e a b) : ∃ n, good e a b n :=
    closed_complete e a b h

  have hall_exchange (C : SimpleGraph (Fin 21))
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7)
      (S : Finset (Fin 21)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (U R : Finset (Fin 21)) (hU : C.IsIndepSet (U : Set (Fin 21)))
      (hUS : Disjoint U S) (hR : R⊆S)
      (hN : ∀ u∈U,∀ s∈S,C.Adj u s → s∈R) : U.card≤R.card := by
    classical
    let W := (S\R)∪U
    have hdis : Disjoint (S\R) U := hUS.symm.mono_left sdiff_subset
    have hWI : C.IsIndepSet (W : Set (Fin 21)) := by
      intro a ha b hb hne hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hI (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hne hab
      · exact (mem_sdiff.mp ha).2 (hN b hb a (mem_sdiff.mp ha).1 hab.symm)
      · exact (mem_sdiff.mp hb).2 (hN a ha b (mem_sdiff.mp hb).1 hab)
      · exact hU ha hb hne hab
    have hWc := hα W hWI
    rw [card_union_of_disjoint hdis,card_sdiff_of_subset hR,hS] at hWc
    have hr := card_le_card hR
    omega

  have singleton_distinct (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7)
      (S : Finset (Fin 21)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (u v p q : Fin 21) (hu : u∉S) (hv : v∉S) (huv : u≠v)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q}) : p≠q := by
    classical
    intro h
    subst q
    have hp' : p∈S.filter (C.Adj u) := by rw [hp]; simp
    have hq' : p∈S.filter (C.Adj v) := by rw [hq]; simp
    have hup := (mem_filter.mp hp').2
    have hvp := (mem_filter.mp hq').2
    have hnp : ¬C.Adj u v := (C.isIndepSet_neighborSet_of_triangleFree ht p) hup.symm hvp.symm huv
    let U : Finset (Fin 21) := {u,v}
    let R : Finset (Fin 21) := {p}
    have hUI : C.IsIndepSet (U : Set (Fin 21)) := by
      intro a ha b hb hne hab
      simp only [U,Finset.mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact hne rfl
      · exact hnp hab
      · exact hnp hab.symm
      · exact hne rfl
    have hUS : Disjoint U S := by simp [U,hu,hv]
    have hRS : R⊆S := by simpa [R] using (mem_filter.mp hp').1
    have hN : ∀ a∈U, ∀ s∈S, C.Adj a s → s∈R := by
      intro a ha s hs had
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · change s∈({p}:Finset (Fin 21)); exact hp ▸ mem_filter.mpr ⟨hs,had⟩
      · change s∈({p}:Finset (Fin 21)); exact hq ▸ mem_filter.mpr ⟨hs,had⟩
    have hh:=hall_exchange C hα S hS hI U R hUI hUS hRS hN
    simp [U,R,huv] at hh

  /- If a third exterior vertex uses only the two distinct singleton
  attachments, the singleton carriers must be adjacent. -/
  have double_overlap_forces_edge (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7)
      (S : Finset (Fin 21)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (u v w p q : Fin 21) (hu : u∉S) (hv : v∉S) (hw : w∉S)
      (huv : u≠v) (huw : u≠w) (hvw : v≠w) (hpq : p≠q)
      (hp : S.filter (C.Adj u)={p}) (hq : S.filter (C.Adj v)={q})
      (hwp : C.Adj w p) (hwq : C.Adj w q) (hW : (S.filter (C.Adj w)).card≤2) : C.Adj u v := by
    classical
    by_contra hnv
    have hp' : p∈S.filter (C.Adj u) := by rw [hp]; simp
    have hq' : q∈S.filter (C.Adj v) := by rw [hq]; simp
    have hnp := (C.isIndepSet_neighborSet_of_triangleFree ht p) (mem_filter.mp hp').2.symm hwp.symm huw
    have hnq := (C.isIndepSet_neighborSet_of_triangleFree ht q) (mem_filter.mp hq').2.symm hwq.symm hvw
    let U : Finset (Fin 21) := {u,v,w}
    let R : Finset (Fin 21) := {p,q}
    have hUI : C.IsIndepSet (U : Set (Fin 21)) := by
      intro a ha b hb hne hab
      simp only [U,Finset.mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
      · exact hne rfl
      · exact hnv hab
      · exact hnp hab
      · exact hnv hab.symm
      · exact hne rfl
      · exact hnq hab
      · exact hnp hab.symm
      · exact hnq hab.symm
      · exact hne rfl
    have hUS : Disjoint U S := by simp [U,hu,hv,hw]
    have hRS : R⊆S := by
      intro a ha
      simp only [R,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact (mem_filter.mp hp').1
      · exact (mem_filter.mp hq').1
    have hRsub : R⊆S.filter (C.Adj w) := by
      intro a ha
      refine mem_filter.mpr ⟨hRS ha,?_⟩
      simp only [R,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hwp
      · exact hwq
    have hRcard : R.card=2 := by simp [R,hpq]
    have hReq : R=S.filter (C.Adj w) := eq_of_subset_of_card_le hRsub (by omega)
    have hN : ∀ a∈U, ∀ s∈S, C.Adj a s → s∈R := by
      intro a ha s hs had
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · have h : s∈({p}:Finset (Fin 21)) := hp ▸ mem_filter.mpr ⟨hs,had⟩
        exact mem_insert.mpr (Or.inl (mem_singleton.mp h))
      · exact mem_insert_of_mem (hq ▸ mem_filter.mpr ⟨hs,had⟩)
      · exact hReq.symm ▸ mem_filter.mpr ⟨hs,had⟩
    have hh:=hall_exchange C hα S hS hI U R hUI hUS hRS hN
    simp [U,R,huv,huw,hvw,hpq] at hh

  let rawEncode (p : Fin 6→Bool) : Fin 64 :=
    Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+
      (if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))

  have raw_encode_spec (p : Fin 6→Bool) (i : Fin 6) :
      (rawEncode p).val.testBit i.val=p i := closed_raw_encode p i

  have raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 4 ↪ Fin 21) :
      ∃ r : Fin 64, ∀ i j : Fin 4, core r i j=true ↔ C.Adj (x i) (x j) := by
    classical
    let p : Fin 6→Bool := ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),
      decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 2) (x 3))]
    refine ⟨rawEncode p,?_⟩
    intro i j
    have he : core (rawEncode p) i j = if i=j then false else p (pairBit i j) := by
      unfold core
      rw [raw_encode_spec]
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [p,pairBit,Fin.ofNat] <;> exact adj_comm C _ _


  let lowEncode (p : Fin 3→Bool) : Fin 8 :=
    Fin.ofNat 8 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0))

  have low_encode_spec (p : Fin 3→Bool) (i : Fin 3) :
      (lowEncode p).val.testBit i.val=p i := closed_low_encode p i

  have cnt_one_zero (a : Fin 8) (h : ∀ i : Fin 3, a.val.testBit i.val=false) : a.val=0 := closed_cnt_zero a h
  have gate_model (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card ≤ 7)
      (S : Finset (Fin 21)) (hS : S.card=7) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (x : Fin 4 ↪ Fin 21) (hx : ∀ i,x i∉S)
      (h1 : ∀ i : Fin 3,(S.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1)
      (h2 : 1 ≤ (S.filter (C.Adj (x 3))).card ∧ (S.filter (C.Adj (x 3))).card ≤ 2)
      (hstar : (S.filter (C.Adj (x 3))).card=2 →
        ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3))) :
      ∃ e : Fin 64, ∃ a : Fin 8, ∃ b : Fin 3,
        eligible e a b ∧ ∃ g : Fin 11 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → edge e a b i j=true := by
    classical
    obtain ⟨e,hc⟩:=raw_exists C x
    let f (i : Fin 3) := Fin.ofNat 4 i.val
    have hf (i : Fin 3) : (f i).val=i.val := by simp [f,Fin.ofNat,Nat.mod_eq_of_lt (show i.val < 4 by omega)]
    have hfi : Function.Injective f := by
      intro i j h
      apply Fin.ext
      simpa only [hf] using congrArg Fin.val h
    have hf3 (i : Fin 3) : f i ≠ 3 := by
      intro h
      have hh:=congrArg Fin.val h
      rw [hf] at hh
      omega
    have hex (i : Fin 3) : ∃ y, S.filter (C.Adj (x (f i)))={y} := card_eq_one.mp (h1 i)
    choose y hy using hex
    have hyS (i : Fin 3) : y i∈S := by
      have hh : y i∈S.filter (C.Adj (x (f i))) := by rw [hy i]; simp
      exact (mem_filter.mp hh).1
    have hyA (i : Fin 3) : C.Adj (x (f i)) (y i) := by
      have hh : y i∈S.filter (C.Adj (x (f i))) := by rw [hy i]; simp
      exact (mem_filter.mp hh).2
    have hyi : Function.Injective y := by
      intro i j h
      by_contra hne
      exact singleton_distinct C ht hα S hS hI (x (f i)) (x (f j)) (y i) (y j)
        (hx _) (hx _) (x.injective.ne (hfi.ne hne)) (hy i) (hy j) h
    let K := univ.image y
    let U := S\K
    let V := U.filter (C.Adj (x 3))
    let R := U\V
    let a := lowEncode (fun i=>decide (C.Adj (x 3) (y i)))
    have hbit (i : Fin 3) : a.val.testBit i.val=true ↔ C.Adj (x 3) (y i) := by
      simp only [a,low_encode_spec,decide_eq_true_eq]
    have hK : K.card=3 := by simp [K,card_image_of_injective _ hyi]
    have hKS : K⊆S := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact hyS i
    have hU : U.card=4 := by rw [card_sdiff_of_subset hKS,hK,hS]
    have hVU : V⊆U := filter_subset _ _
    have hVS : V⊆S := hVU.trans sdiff_subset
    have hR : R.card=4-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hpart : S.filter (C.Adj (x 3))=(K.filter (C.Adj (x 3)))∪V := by
      ext u
      constructor
      · intro hu
        obtain ⟨hs,ha⟩:=mem_filter.mp hu
        by_cases hk : u∈K
        · exact mem_union_left _ (mem_filter.mpr ⟨hk,ha⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,hk⟩,ha⟩)
      · intro hu
        rcases mem_union.mp hu with hu|hu
        · exact mem_filter.mpr ⟨hKS (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
        · exact mem_filter.mpr ⟨hVS hu,(mem_filter.mp hu).2⟩
    have hpartd : Disjoint (K.filter (C.Adj (x 3))) V := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (mem_sdiff.mp (hVU hv)).2 (mem_filter.mp hu).1
    have hmap : K.filter (C.Adj (x 3))=((univ : Finset (Fin 3)).filter (fun i=>a.val.testBit i.val=true)).image y := by
      ext u
      constructor
      · intro hu
        obtain ⟨i,_,rfl⟩:=mem_image.mp (mem_filter.mp hu).1
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(hbit i).mpr (mem_filter.mp hu).2⟩,rfl⟩
      · intro hu
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
        exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(hbit i).mp (mem_filter.mp hi).2⟩
    have hcnt : (S.filter (C.Adj (x 3))).card=cnt a+V.card := by
      rw [hpart,card_union_of_disjoint hpartd,hmap,card_image_of_injective _ hyi] <;> rfl
    have hb2 : V.card ≤ 2 := by omega
    let b : Fin 3 := ⟨V.card,by omega⟩
    have hb : b.val=V.card := rfl
    have hsingle : cnt a+b.val=1 → a.val=0 := by
      intro h
      apply cnt_one_zero a
      intro i
      by_contra hn
      have ht' : a.val.testBit i.val=true := Bool.eq_true_of_not_eq_false hn
      have hAdj := (hbit i).mp ht'
      have hs : ({y i}:Finset (Fin 21))⊆S.filter (C.Adj (x 3)) := by
        intro u hu
        rw [mem_singleton.mp hu]
        exact mem_filter.mpr ⟨hyS i,hAdj⟩
      have hcard : (S.filter (C.Adj (x 3))).card ≤ ({y i}:Finset (Fin 21)).card := by simp; omega
      have he := eq_of_subset_of_card_le hs hcard
      exact singleton_distinct C ht hα S hS hI (x (f i)) (x 3) (y i) (y i)
        (hx _) (hx _) (x.injective.ne (hf3 i)) (hy i) he.symm rfl
    have hnedge (i : Fin 3) (hi : a.val.testBit i.val=true) :
        core e (f i) 3=false := by
      by_contra hh
      have ha : core e (f i) 3=true := Bool.eq_true_of_not_eq_false hh
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (y i))
        (hyA i).symm ((hbit i).mp hi).symm (x.injective.ne (hf3 i)) ((hc _ _).mp ha)
    have hoverlap (i j : Fin 3) (hij : i≠j) (hi : a.val.testBit i.val=true) (hj : a.val.testBit j.val=true) :
        core e (f i) (f j)=true := (hc _ _).mpr
      (double_overlap_forces_edge C ht hα S hS hI (x (f i)) (x (f j)) (x 3) (y i) (y j)
        (hx _) (hx _) (hx _) (x.injective.ne (hfi.ne hij)) (x.injective.ne (hf3 i)) (x.injective.ne (hf3 j))
        (hyi.ne hij) (hy i) (hy j) ((hbit i).mp hi) ((hbit j).mp hj) h2.2)
    have htri (i j k : Fin 4) : ¬ (core e i j=true ∧ core e i k=true ∧ core e j k=true) := by
      rintro ⟨hij,hik,hjk⟩
      have ha := (hc _ _).mp hjk
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (x i))
        ((hc _ _).mp hij) ((hc _ _).mp hik) ha.ne ha
    have hel : eligible e a b := by
      refine ⟨by omega,by omega,hsingle,hnedge,hoverlap,htri,?_⟩
      intro h
      exact fun ⟨h0,h1,h2⟩=>hstar (by omega) ⟨(hc _ _).mp h0,(hc _ _).mp h1,(hc _ _).mp h2⟩
    let p := [x 0,x 1,x 2,x 3]
    let q := [y 0,y 1,y 2]
    let p0 := p++q
    let p1 := p0++V.toList
    let l := p1++R.toList
    have hp : p.length=4 := rfl
    have hq : q.length=3 := rfl
    have hp0 : p0.length=7 := by simp [p0,hp,hq]
    have hp1 : p1.length=7+b.val := by simp [p1,hp0,hb]
    have hl : l.length=11 := by simp only [l,List.length_append,hp1,length_toList,hR,hb]; omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 4)≠1 by decide),x.injective.ne (show (0:Fin 4)≠2 by decide),
        x.injective.ne (show (0:Fin 4)≠3 by decide),x.injective.ne (show (1:Fin 4)≠2 by decide),
        x.injective.ne (show (1:Fin 4)≠3 by decide),x.injective.ne (show (2:Fin 4)≠3 by decide)]
    have hqn : q.Nodup := by simp [q,hyi.ne (show (0:Fin 3)≠1 by decide),
      hyi.ne (show (0:Fin 3)≠2 by decide),hyi.ne (show (1:Fin 3)≠2 by decide)]
    have hpS (u : Fin 21) (hu : u∈p) : u∉S := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl  <;> exact hx _
    have hqK (u : Fin 21) (hu : u∈q) : u∈K := by
      simp only [q,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl  <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have hUnK (u : Fin 21) (hu : u∈U) : u∉K := (mem_sdiff.mp hu).2
    have hRsub : R⊆U := sdiff_subset
    have hRS : R⊆S := hRsub.trans sdiff_subset
    have hp0n : p0.Nodup := by
      apply List.nodup_append.mpr
      exact ⟨hpn,hqn,fun u hu v hv h=>hpS u hu (h.symm ▸ hKS (hqK v hv))⟩
    have hp1n : p1.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp0n,V.nodup_toList,?_⟩
      intro u hu v hv h
      have hv' := mem_toList.mp hv
      rcases List.mem_append.mp hu with hu|hu
      · exact hpS u hu (h.symm ▸ hVS hv')
      · exact hUnK v (hVU hv') (h ▸ hqK u hu)
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp1n,R.nodup_toList,?_⟩
      intro u hu v hv h
      have hv' := mem_toList.mp hv
      rcases List.mem_append.mp hu with hu|hu
      · rcases List.mem_append.mp hu with hu|hu
        · exact hpS u hu (h.symm ▸ hRS hv')
        · exact hUnK v (hRsub hv') (h ▸ hqK u hu)
      · exact (mem_sdiff.mp hv').2 (h ▸ mem_toList.mp hu)
    let g : Fin 11 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 11) (hi : i.val < 4) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gY (i : Fin 11) (h0 : 4 ≤ i.val) (h1 : i.val < 7) :
        g i=y ⟨i.val-4,by omega⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),List.getElem_append_right (show p.length ≤ i.val by omega)]
      have hv : i.val=4 ∨ i.val=5 ∨ i.val=6 := by omega
      rcases hv with hv|hv|hv <;> simp [q,hv,hp]
    have gV (i : Fin 11) (h0 : 7 ≤ i.val) (h1 : i.val < 7+b.val) : g i∈V := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p1.length by omega),List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gR (i : Fin 11) (h0 : 7+b.val ≤ i.val) : g i∈R := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gS (i : Fin 11) (h0 : 4 ≤ i.val) : g i∈S := by
      by_cases h1 : i.val < 7
      · rw [gY i h0 h1]; exact hyS _
      by_cases h2 : i.val < 7+b.val
      · exact hVS (gV i (by omega) h2)
      · exact hRS (gR i (by omega))
    refine ⟨e,a,b,hel,g,?_⟩
    have symm : ∀ i j : Fin 11, edge e a b i j=edge e a b j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 11, i < j → C.Adj (g i) (g j) → edge e a b i j=true by
      intro i j hadj
      rcases lt_trichotomy i j with hi|rfl|hj
      · exact hh i j hi hadj
      · exact (hadj.ne rfl).elim
      · rw [symm]
        exact hh j i hj hadj.symm
    intro i j hij hadj
    have hv : i.val < j.val := hij
    have hne : i≠j := ne_of_lt hij
    simp only [edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj : j.val < 4
    · rw [if_pos hj]
      have hi : i.val < 4 := by omega
      rw [g0 i hi,g0 j hj] at hadj
      have hfi : Fin.ofNat 4 i.val=(⟨i.val,hi⟩:Fin 4) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 4 j.val=(⟨j.val,hj⟩:Fin 4) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr hadj
    rw [if_neg hj]
    by_cases hi : i.val < 3
    · rw [if_pos hi,decide_eq_true_eq]
      let k : Fin 3 := ⟨i.val,hi⟩
      have hk : f k=(⟨i.val,by omega⟩:Fin 4) := Fin.ext (hf k)
      rw [g0 i (by omega),←hk] at hadj
      have hmem : g j∈S.filter (C.Adj (x (f k))) := mem_filter.mpr ⟨gS j (by omega),hadj⟩
      rw [hy k,mem_singleton] at hmem
      let j' : Fin 11 := ⟨4+i.val,by omega⟩
      have hj' : g j'=y k := by
        rw [gY j' (by simp [j']) (by simp [j']; omega)]
        congr 1
        apply Fin.ext
        simp [j',k]
      exact congrArg Fin.val (g.injective (hmem.trans hj'.symm))
    rw [if_neg hi]
    by_cases hi3 : i.val=3
    · rw [if_pos hi3]
      have hgi : g i=x 3 := by rw [g0 i (by omega)]; congr 1; exact Fin.ext hi3
      rw [hgi] at hadj
      by_cases hj7 : j.val < 7
      · rw [if_pos hj7,gY j (by omega) hj7] at *
        exact (hbit ⟨j.val-4,by omega⟩).mpr hadj
      rw [if_neg hj7,decide_eq_true_eq]
      by_contra hh
      exact (mem_sdiff.mp (gR j (by omega))).2 (mem_filter.mpr ⟨hRsub (gR j (by omega)),hadj⟩)
    rw [if_neg hi3]
    exact (hI (gS i (by omega)) (gS j (by omega)) hadj.ne hadj).elim

  obtain ⟨e,a,b,he,g,hs⟩:=gate_model C ht hα S hS hI x hx h1 h2 hstar
  obtain ⟨n,hi,hm⟩:=complete e a b he
  let f := g ∘ decode n
  have hf := g.injective.comp hi
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro i j h
  refine (compl_adj C _ _).mpr ⟨fun he=>h.1 (hf he),?_⟩
  intro hadj
  exact Bool.noConfusion (h.2.symm.trans (hm i j (hs _ _ hadj)))


/-- Independence number at most six. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

/-- Independence number seven, with the new sufficient attachment gate absent. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤7) →
    (∃ S : Finset (Fin 21), S.card=7 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ (S : Finset (Fin 21)) (x : Fin 4 ↪ Fin 21), S.card=7 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) → (∀ i : Fin 3, (S.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1) →
      (1≤(S.filter (C.Adj (x 3))).card ∧ (S.filter (C.Adj (x 3))).card≤2) →
      ((S.filter (C.Adj (x 3))).card=2 →
        ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3))) → False) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 C ht hd ha
  by_cases h6 : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤6
  · exact h1 C ht hd h6
  push Not at h6
  obtain ⟨S,hI,hS⟩:=h6
  have hS7 : S.card=7 := by have hh:=ha S hI; omega
  by_cases hg : ∃ (T : Finset (Fin 21)) (x : Fin 4 ↪ Fin 21), T.card=7 ∧ C.IsIndepSet (T : Set (Fin 21)) ∧
      (∀ i, x i∉T) ∧
      (∀ i : Fin 3, (T.filter (C.Adj (x (Fin.ofNat 4 i.val)))).card=1) ∧
      (1≤(T.filter (C.Adj (x 3))).card ∧ (T.filter (C.Adj (x 3))).card≤2) ∧
      ((T.filter (C.Adj (x 3))).card=2 →
        ¬(C.Adj (x 0) (x 3) ∧ C.Adj (x 1) (x 3) ∧ C.Adj (x 2) (x 3)))
  · obtain ⟨T,x,hT,hTI,hx,h1,h2,hstar⟩:=hg
    exact gate_embeds C ht ha T hT hTI x hx h1 h2 hstar
  · apply h2 C ht hd ha ⟨S,hS7,hI⟩
    intro T x hT hTI hx h1 h2 hstar
    exact hg ⟨T,x,hT,hTI,hx,h1,h2,hstar⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
