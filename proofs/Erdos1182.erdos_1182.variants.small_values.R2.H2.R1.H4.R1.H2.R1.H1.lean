import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Exactly three exterior branching vertices. Normalize the induced exterior
graph into a three-vertex forest with private leaves and independent matching
components. All masks but two special allocations have explicit exterior
embeddings or an independent eleven-set. The exceptions admit one additional
vertex, or contradict the minimum branch count after changing the ten-set. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H1
namespace H4Attachment
def mask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m

def target (m : Fin 4) : SimpleGraph (Fin 12) :=
  { Adj := fun i j => i ≠ j ∧ (mask m).testBit ((min i j).val*12+(max i j).val) = false,
    symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
    loopless := ⟨by simp⟩ }

end H4Attachment
namespace H4Branch
def branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
    ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem no_branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a b c : Fin 23)
    (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
  by_contra h
  exact hn ⟨b,hb,c,hc,h,hab,hac⟩

end H4Branch
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem exact_pair_order (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
    ∃ (l : List (Fin 23)) (q:Nat), l.Nodup ∧ l.toFinset=T ∧ 2*q≤l.length ∧
      ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
        (C.Adj l[i] l[j] ↔ i≠j ∧ i<2*q ∧ j<2*q ∧ i/2=j/2) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hE : ∃ x∈T, ∃ y∈T, C.Adj x y
    · obtain ⟨x,hx,y,hy,hxy⟩ := hE
      let U := (T.erase x).erase y
      have hus : U⊂T := by
        apply Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      have hu : U⊆T := hus.subset
      obtain ⟨l,q,hn,hl,hq,hord⟩ := ih U hus (fun a b c ha hb hc hab hac =>
        hm a b c (hu ha) (hu hb) (hu hc) hab hac)
      have hxn : x∉l := by
        intro h
        have h' : x∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      have hyn : y∉l := by
        intro h
        have h' : y∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      refine ⟨x::y::l,q+1, by simp [hxn,hyn,hxy.ne,hn], ?_,by simp <;> omega,?_⟩
      · rw [List.toFinset_cons,List.toFinset_cons,hl]
        ext a
        simp only [mem_insert,U,mem_erase]
        by_cases hax : a=x <;> by_cases hay : a=y <;> simp_all
      · intro i j hi hj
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
        have hnoX (i:Nat) (hi:i<l.length):¬C.Adj x l[i]:=fun h=>
          hnoty i hi (hm x y l[i] hx hy (hu (hmember i hi)) hxy h).symm
        have hnoY (i:Nat) (hi:i<l.length):¬C.Adj y l[i]:=fun h=>
          hnotx i hi (hm y x l[i] hy hx (hu (hmember i hi)) hxy.symm h).symm
        have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
          by_cases h : n < 2
          · omega
          · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
        obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · simp
          · simp [hxy] <;> omega
          · have hj' : j < l.length := by omega
            simp [hnoX j hj'] <;> omega
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · simp [hxy.symm] <;> omega
          · simp
          · have hj' : j < l.length := by omega
            simp [hnoY j hj'] <;> omega
        · have hi' : i < l.length := by omega
          obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · have h:¬C.Adj l[i] x:=fun h=>hnoX i hi' h.symm
            simp [h] <;> omega
          · have h:¬C.Adj l[i] y:=fun h=>hnoY i hi' h.symm
            simp [h] <;> omega
          · have hj' : j < l.length := by omega
            simp only [List.getElem_cons_succ]
            rw [hord i j hi' hj']
            omega
    · refine ⟨T.toList,0,T.nodup_toList,by simp,by simp,?_⟩
      intro i j hi hj
      have h:¬C.Adj T.toList[i] T.toList[j]:=fun ha=>
        hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩
      simp [h]
end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch

def core (e:Fin 3) (i j:Fin 3):Bool :=
  (i≠j) && (e.val≥1 && min i.val j.val=0 && max i.val j.val=1 ||
    e.val=2 && min i.val j.val=1 && max i.val j.val=2)

def need (e:Fin 3) (i:Fin 3):Nat := ![![2,2,2],![1,1,2],![1,0,1]] e i

def eligible (e:Fin 3) (a b c:Fin 11) (q:Fin 6):Prop :=
  a.val+b.val+c.val+2*q.val≤10 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val
instance (e:Fin 3) (a b c:Fin 11) (q:Fin 6):Decidable (eligible e a b c q):=by unfold eligible;infer_instance

def edge (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (i j:Fin 13):Bool :=
  if i=j then false else
  let u:=(min i j).val
  let v:=(max i j).val
  if v<3 then core e (Fin.ofNat 3 u) (Fin.ofNat 3 v)
  else if u=0 then decide (v<3+a.val)
  else if u=1 then decide (3+a.val≤v ∧ v<3+a.val+b.val)
  else if u=2 then decide (3+a.val+b.val≤v ∧ v<3+a.val+b.val+c.val)
  else let s:=3+a.val+b.val+c.val
       decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)

def decode (n:Nat) (i:Fin 12):Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
def good (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat):Prop :=
  Function.Injective (decode n) ∧
    ∀ i j:Fin 12,edge e a b c q (decode n i) (decode n j)=true→
      (H4Attachment.mask m).testBit ((min i j).val*12+(max i j).val)=true
instance (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat):Decidable (good m e a b c q n):=by unfold good;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem lift_mask {k:Nat} (m:Fin 4) (C:SimpleGraph (Fin 23)) (x:Fin k ↪ Fin 23)
    (ed:Fin k→Fin k→Bool) (f:Fin 12→Fin k) (hf:Function.Injective f)
    (hm:∀ i j:Fin 12,ed (f i) (f j)=true→(H4Attachment.mask m).testBit ((min i j).val*12+(max i j).val)=true)
    (he:∀ i j,C.Adj (x i) (x j)→ed i j=true):H4Attachment.target m ⊑ Cᶜ := by
  let g:Fin 12 ↪ Fin 23:=⟨x ∘ f,x.injective.comp hf⟩
  refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
  intro i j h
  obtain ⟨hne,hbit⟩:=h
  change g i≠g j ∧ ¬C.Adj (g i) (g j)
  exact ⟨g.injective.ne hne,fun hc=>Bool.noConfusion (hbit.symm.trans (hm i j (he _ _ hc)))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem lift_good (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat)
    (h:good m e a b c q n) (C:SimpleGraph (Fin 23)) (x:Fin 13 ↪ Fin 23)
    (he:∀ i j,C.Adj (x i) (x j)→edge e a b c q i j=true):H4Attachment.target m ⊑ Cᶜ :=
  lift_mask m C x _ _ h.1 h.2 he

def coreRaw (r:Fin 8) (i j:Fin 3):Bool :=
  if i=j then false else
  if (min i j).val=0 then r.val.testBit ((max i j).val-1) else r.val.testBit 2

def rawPerm (r:Fin 8):Fin 3→Fin 3 :=
  ![![0,1,2],![0,1,2],![0,2,1],![1,0,2],![1,2,0],![0,1,2],![0,2,1],![0,1,2]] r

def rawKind (r:Fin 8):Fin 3:=![0,1,1,2,1,2,2,0] r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem raw_check (r:Fin 8) (hr:r≠7):
    Function.Injective (rawPerm r) ∧
      ∀ i j,coreRaw r (rawPerm r i) (rawPerm r j)=core (rawKind r) i j := by
  fin_cases r <;> revert hr <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem choose_three (C:SimpleGraph (Fin 23)) (T:Finset (Fin 23)) (ht:C.CliqueFree 3)
    (hB:(T.filter (branch C T)).card=3):
    ∃ (x:Fin 3 ↪ Fin 23) (e:Fin 3),
      (∀ i,x i∈T ∧ branch C T (x i)) ∧
      (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
      ∀ i j,core e i j=true↔C.Adj (x i) (x j) := by
  classical
  let B:=T.filter (branch C T)
  let E:Fin 3 ≃ B:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact hB.symm)
  let y:Fin 3 ↪ Fin 23:=E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let r:Fin 8:=⟨(decide (C.Adj (y 0) (y 1))).toNat+2*(decide (C.Adj (y 0) (y 2))).toNat+4*(decide (C.Adj (y 1) (y 2))).toNat,by
    cases (decide (C.Adj (y 0) (y 1))) <;> cases (decide (C.Adj (y 0) (y 2))) <;> cases (decide (C.Adj (y 1) (y 2))) <;> decide⟩
  have hr:∀ i j,coreRaw r i j=true↔C.Adj (y i) (y j):=by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [coreRaw,r] <;>
      (by_cases h01:C.Adj (y 0) (y 1) <;> by_cases h02:C.Adj (y 0) (y 2) <;> by_cases h12:C.Adj (y 1) (y 2) <;> simp_all [adj_comm C (y 0) (y 1),adj_comm C (y 0) (y 2),adj_comm C (y 1) (y 2)] <;> decide)
  have hn:r≠7:=by
    intro h
    have h1: C.Adj (y 0) (y 1):=(hr 0 1).mp (by rw [h];decide)
    have h2: C.Adj (y 0) (y 2):=(hr 0 2).mp (by rw [h];decide)
    have h3: C.Adj (y 1) (y 2):=(hr 1 2).mp (by rw [h];decide)
    exact (C.isIndepSet_neighborSet_of_triangleFree ht (y 0)) h1 h2 (y.injective.ne (by decide)) h3
  obtain ⟨hinj,hc⟩:=raw_check r hn
  let x:Fin 3 ↪ Fin 23:=⟨y ∘ rawPerm r,y.injective.comp hinj⟩
  refine ⟨x,rawKind r,?_,?_,?_⟩
  · intro i;exact mem_filter.mp (E (rawPerm r i)).property
  · intro w hw hne hb
    let v:B:=⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
    obtain ⟨i,hi⟩:=Finite.surjective_of_injective hinj (E.symm v)
    apply hne i
    change w=y (rawPerm r i)
    rw [hi]
    exact (congrArg Subtype.val (E.apply_symm_apply v)).symm
  · intro i j
    rw [←hc i j]
    exact hr _ _
end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
def edgeS (a c:Fin 11) (q:Fin 6) (mask:Nat) (i j:Fin 14):Bool :=
  if i.val<13 then
    if j.val<13 then edge 2 a 0 c q (Fin.ofNat 13 i.val) (Fin.ofNat 13 j.val)
    else mask.testBit i.val
  else if j.val<13 then mask.testBit j.val else false
def decodeS (n:Nat) (i:Fin 12):Fin 14:=Fin.ofNat 14 (n/16^i.val%16)
def goodS (m:Fin 4) (a c:Fin 11) (q:Fin 6) (mask n:Nat):Prop :=
  Function.Injective (decodeS n) ∧
    ∀ i j:Fin 12,edgeS a c q mask (decodeS n i) (decodeS n j)=true→
      (H4Attachment.mask m).testBit ((min i j).val*12+(max i j).val)=true
instance (m:Fin 4) (a c:Fin 11) (q:Fin 6) (mask n:Nat):Decidable (goodS m a c q mask n):=by unfold goodS;infer_instance
def prefix2 : Fin 4→Nat := ![5, 12, 17, 26]
def mask2 : Fin 4→Fin 16→Nat := ![![2725, 2757, 2853, 2885, 3237, 3269, 3365, 3397, 4773, 4805, 4901, 4933, 5285, 5317, 5413, 5445],![2732, 2764, 2860, 2892, 3244, 3276, 3372, 3404, 4780, 4812, 4908, 4940, 5292, 5324, 5420, 5452],![2737, 2769, 2865, 2897, 3249, 3281, 3377, 3409, 4785, 4817, 4913, 4945, 5297, 5329, 5425, 5457],![2746, 2778, 2874, 2906, 3258, 3290, 3386, 3418, 4794, 4826, 4922, 4954, 5306, 5338, 5434, 5466]]
def cert2 : Fin 4→Fin 16→Nat := ![![222519976277261, 222451256800781, 222520227935501, 222451508459021, 221420464649485, 221351745173005, 221420716307725, 221351996831245, 204927790232845, 204859070756365, 204928041891085, 204859322414605, 203828278605069, 203759559128589, 203828530263309, 203759810786829],![222519974118701, 222451254642221, 222520225776941, 222451506300461, 221420462490925, 221351743014445, 221420714149165, 221351994672685, 204927788074285, 204859068597805, 204928039732525, 204859320256045, 203828276446509, 203759556970029, 203828528104749, 203759808628269],![222519976277261, 222451256800781, 222520227935501, 222451508459021, 221420464649485, 221351745173005, 221420716307725, 221351996831245, 204927790232845, 204859070756365, 204928041891085, 204859322414605, 203828278605069, 203759559128589, 203828530263309, 203759810786829],![222515682354461, 222446962877981, 222515934012701, 222447214536221, 221416170726685, 221347451250205, 221416422384925, 221347702908445, 204923496310045, 204854776833565, 204923747968285, 204855028491805, 203823984682269, 203755265205789, 203824236340509, 203755516864029]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem cert2_good (p:Fin 4) (k:Fin 16):goodS 2 1 1 4 (mask2 p k) (cert2 p k) := by
  fin_cases p <;> revert k <;> decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem mask2_bit (p:Fin 4) (k:Fin 16) (i:Fin 13):
    (mask2 p k).testBit i.val = if i.val<5 then (prefix2 p).testBit i.val
      else decide ((i.val-5)%2=(k.val.testBit ((i.val-5)/2)).toNat) := by
  fin_cases p <;> revert k i <;> decide
def prefix0 : Fin 3→Nat := ![5, 124, 1921]
def mask0 : Fin 3→Fin 2→Nat := ![![2053, 4101],![2172, 4220],![3969, 6017]]
def cert0 : Fin 3→Fin 2→Nat := ![![186398984622539, 186398984622524],![222754566898803, 205162380854387],![218064529991735, 200472343947319]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem cert0_good (p:Fin 3) (k:Fin 2):goodS 0 4 4 1 (mask0 p k) (cert0 p k) := by
  fin_cases p <;> revert k <;> decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem mask0_bit (p:Fin 3) (k:Fin 2) (i:Fin 13):
    (mask0 p k).testBit i.val = if i.val<11 then (prefix0 p).testBit i.val
      else decide ((i.val-11)%2=(k.val.testBit ((i.val-11)/2)).toNat) := by
  fin_cases p <;> revert k i <;> decide
end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch

def IndBits (a c:Fin 11) (q:Fin 6) (A:Fin 13→Bool):Prop :=
  ∀ i j,edge 2 a 0 c q i j=true→¬(A i=true ∧ A j=true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem bits_independent (a c:Fin 11) (q:Fin 6) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 2 a 0 c q i j=true↔C.Adj (g i) (g j))
    (w:Fin 23):IndBits a c q (fun i=>decide (C.Adj w (g i))) := by
  intro i j hij h
  have ha: C.Adj w (g i):=of_decide_eq_true h.1
  have hb: C.Adj w (g j):=of_decide_eq_true h.2
  have hc: C.Adj (g i) (g j):=(he _ _).mp hij
  exact (C.isIndepSet_neighborSet_of_triangleFree ht w) ha hb hc.ne hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem lift_oneS (m:Fin 4) (a c:Fin 11) (q:Fin 6) (mask n:Nat)
    (h:goodS m a c q mask n) (C:SimpleGraph (Fin 23))
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,C.Adj (g i) (g j)→edge 2 a 0 c q i j=true)
    (w:Fin 23) (hw:∀ i,g i≠w)
    (ha:∀ i,C.Adj w (g i)→mask.testBit i.val=true):H4Attachment.target m ⊑ Cᶜ := by
  let f:Fin 14→Fin 23:=Fin.addCases (m:=13) (n:=1) (motive:=fun _=>Fin 23) g (fun _=>w)
  have hL (i:Fin 13):f (Fin.castAdd 1 i)=g i:=Fin.addCases_left _
  have hR (i:Fin 1):f (Fin.natAdd 13 i)=w:=Fin.addCases_right _
  have hf:Function.Injective f:=by
    intro i j
    refine Fin.addCases (m:=13) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>f (Fin.castAdd 1 i)=f j→Fin.castAdd 1 i=j) ?_ ?_ j
      · intro j h;rw [hL,hL] at h;exact congrArg (Fin.castAdd 1) (g.injective h)
      · intro j h;rw [hL,hR] at h;exact (hw i h).elim
    · intro i
      refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>f (Fin.natAdd 13 i)=f j→Fin.natAdd 13 i=j) ?_ ?_ j
      · intro j h;rw [hR,hL] at h;exact (hw j h.symm).elim
      · intro j _;exact congrArg (Fin.natAdd 13) (Subsingleton.elim _ _)
  let y:Fin 14 ↪ Fin 23:=⟨f,hf⟩
  apply lift_mask m C y (edgeS a c q mask) (decodeS n) h.1 h.2
  intro i j
  change C.Adj (f i) (f j)→edgeS a c q mask i j=true
  refine Fin.addCases (m:=13) (n:=1) (motive:=fun i=>C.Adj (f i) (f j)→edgeS a c q mask i j=true) ?_ ?_ i
  · intro i
    refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>C.Adj (f (Fin.castAdd 1 i)) (f j)→edgeS a c q mask (Fin.castAdd 1 i) j=true) ?_ ?_ j
    · intro j h;rw [hL,hL] at h
      have hi:Fin.ofNat 13 i.val=i:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
      have hj:Fin.ofNat 13 j.val=j:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
      simpa [edgeS,hi,hj,i.isLt,j.isLt] using he i j h
    · intro j h;rw [hL,hR] at h
      simpa [edgeS,i.isLt,show ¬13+j.val<13 by omega] using ha i h.symm
  · intro i
    refine Fin.addCases (m:=13) (n:=1) (motive:=fun j=>C.Adj (f (Fin.natAdd 13 i)) (f j)→edgeS a c q mask (Fin.natAdd 13 i) j=true) ?_ ?_ j
    · intro j h;rw [hR,hL] at h
      simpa [edgeS,j.isLt,show ¬13+i.val<13 by omega] using ha j h
    · intro j h;rw [hR,hR] at h;exact (h.ne rfl).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem prefix2_cover (a b c d e:Bool)
    (h01:¬(a=true∧b=true)) (h12:¬(b=true∧c=true))
    (h03:¬(a=true∧d=true)) (h24:¬(c=true∧e=true)):
    ∃ p:Fin 4, (a=true→(prefix2 p).testBit 0=true) ∧
      (b=true→(prefix2 p).testBit 1=true) ∧ (c=true→(prefix2 p).testBit 2=true) ∧
      (d=true→(prefix2 p).testBit 3=true) ∧ (e=true→(prefix2 p).testBit 4=true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem mask2_cover (A:Fin 13→Bool) (h:IndBits 1 1 4 A):
    ∃ p:Fin 4,∃ k:Fin 16,∀ i:Fin 13,A i=true→(mask2 p k).testBit i.val=true := by
  obtain ⟨p,h0,h1,h2,h3,h4⟩:=prefix2_cover (A 0) (A 1) (A 2) (A 3) (A 4)
    (h 0 1 (by decide)) (h 1 2 (by decide)) (h 0 3 (by decide)) (h 2 4 (by decide))
  let k:Fin 16:=⟨(A 6).toNat+2*(A 8).toNat+4*(A 10).toNat+8*(A 12).toNat,by
    cases (A 6) <;> cases (A 8) <;> cases (A 10) <;> cases (A 12) <;> decide⟩
  have hk (j:Fin 4):k.val.testBit j.val=A (Fin.ofNat 13 (6+2*j.val)):=by
    fin_cases j <;> cases h6:A 6 <;> cases h8:A 8 <;> cases h10:A 10 <;> cases h12:A 12 <;>
      simp [k,h6,h8,h10,h12,Fin.ofNat] <;> decide
  refine ⟨p,k,?_⟩
  intro i hi
  rw [mask2_bit]
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · change decide (0 = (k.val.testBit 0).toNat)=true
    have hbit : k.val.testBit 0 = A 6 := hk 0
    rw [hbit]
    change decide (0=(A 6).toNat)=true
    have hh: A 6=false:=Bool.eq_false_iff.mpr (fun h' =>h 5 6 (by decide) ⟨hi,h'⟩)
    simp [hh]
  · change decide (1 = (k.val.testBit 0).toNat)=true
    have hbit : k.val.testBit 0 = A 6 := hk 0
    rw [hbit]
    change decide (1=(A 6).toNat)=true
    change A 6=true at hi
    simp [hi]
  · change decide (0 = (k.val.testBit 1).toNat)=true
    have hbit : k.val.testBit 1 = A 8 := hk 1
    rw [hbit]
    change decide (0=(A 8).toNat)=true
    have hh: A 8=false:=Bool.eq_false_iff.mpr (fun h' =>h 7 8 (by decide) ⟨hi,h'⟩)
    simp [hh]
  · change decide (1 = (k.val.testBit 1).toNat)=true
    have hbit : k.val.testBit 1 = A 8 := hk 1
    rw [hbit]
    change decide (1=(A 8).toNat)=true
    change A 8=true at hi
    simp [hi]
  · change decide (0 = (k.val.testBit 2).toNat)=true
    have hbit : k.val.testBit 2 = A 10 := hk 2
    rw [hbit]
    change decide (0=(A 10).toNat)=true
    have hh: A 10=false:=Bool.eq_false_iff.mpr (fun h' =>h 9 10 (by decide) ⟨hi,h'⟩)
    simp [hh]
  · change decide (1 = (k.val.testBit 2).toNat)=true
    have hbit : k.val.testBit 2 = A 10 := hk 2
    rw [hbit]
    change decide (1=(A 10).toNat)=true
    change A 10=true at hi
    simp [hi]
  · change decide (0 = (k.val.testBit 3).toNat)=true
    have hbit : k.val.testBit 3 = A 12 := hk 3
    rw [hbit]
    change decide (0=(A 12).toNat)=true
    have hh: A 12=false:=Bool.eq_false_iff.mpr (fun h' =>h 11 12 (by decide) ⟨hi,h'⟩)
    simp [hh]
  · change decide (1 = (k.val.testBit 3).toNat)=true
    have hbit : k.val.testBit 3 = A 12 := hk 3
    rw [hbit]
    change decide (1=(A 12).toNat)=true
    change A 12=true at hi
    simp [hi]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem mask0_cover (A:Fin 13→Bool) (h:IndBits 4 4 1 A)
    (hEnd:A 0=true∨A 2=true):∃ p:Fin 3,∃ k:Fin 2,∀ i:Fin 13,A i=true→(mask0 p k).testBit i.val=true := by
  have hpre:∃ p:Fin 3,∀ i:Fin 11,A (Fin.ofNat 13 i.val)=true→(prefix0 p).testBit i.val=true:=by
    by_cases h0:A 0=true
    · by_cases h2:A 2=true
      · refine ⟨0,?_⟩
        intro i hi
        fin_cases i
        · decide
        · exact (h 0 1 (by decide) ⟨h0,hi⟩).elim
        · decide
        · exact (h 0 3 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 4 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 5 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 6 (by decide) ⟨h0,hi⟩).elim
        · exact (h 2 7 (by decide) ⟨h2,hi⟩).elim
        · exact (h 2 8 (by decide) ⟨h2,hi⟩).elim
        · exact (h 2 9 (by decide) ⟨h2,hi⟩).elim
        · exact (h 2 10 (by decide) ⟨h2,hi⟩).elim
      · refine ⟨2,?_⟩
        intro i hi
        fin_cases i
        · decide
        · exact (h 0 1 (by decide) ⟨h0,hi⟩).elim
        · exact (h2 hi).elim
        · exact (h 0 3 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 4 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 5 (by decide) ⟨h0,hi⟩).elim
        · exact (h 0 6 (by decide) ⟨h0,hi⟩).elim
        · decide
        · decide
        · decide
        · decide
    · have h2:A 2=true:=hEnd.resolve_left h0
      refine ⟨1,?_⟩
      intro i hi
      fin_cases i
      · exact (h0 hi).elim
      · exact (h 2 1 (by decide) ⟨h2,hi⟩).elim
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact (h 2 7 (by decide) ⟨h2,hi⟩).elim
      · exact (h 2 8 (by decide) ⟨h2,hi⟩).elim
      · exact (h 2 9 (by decide) ⟨h2,hi⟩).elim
      · exact (h 2 10 (by decide) ⟨h2,hi⟩).elim
  obtain ⟨p,hp⟩:=hpre
  let k:Fin 2:=⟨(A 12).toNat,by cases (A 12) <;> decide⟩
  have hk:k.val.testBit 0=A 12:=by cases h12:A 12 <;> simp [k,h12] <;> decide
  refine ⟨p,k,?_⟩
  intro i hi
  rw [mask0_bit]
  fin_cases i
  · exact hp 0 hi
  · exact hp 1 hi
  · exact hp 2 hi
  · exact hp 3 hi
  · exact hp 4 hi
  · exact hp 5 hi
  · exact hp 6 hi
  · exact hp 7 hi
  · exact hp 8 hi
  · exact hp 9 hi
  · exact hp 10 hi
  · change decide (0=(k.val.testBit 0).toNat)=true
    rw [hk]
    have hh:A 12=false:=Bool.eq_false_iff.mpr (fun h' =>h 11 12 (by decide) ⟨hi,h'⟩)
    simp [hh]
  · change decide (1=(k.val.testBit 0).toNat)=true
    rw [hk]
    change A 12=true at hi
    simp [hi]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem rescue2 (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 2 1 0 1 4 i j=true↔C.Adj (g i) (g j))
    (w:Fin 23) (hw:∀ i,g i≠w):H4Attachment.target 2 ⊑ Cᶜ := by
  obtain ⟨p,k,h⟩:=mask2_cover _ (bits_independent 1 1 4 C ht g he w)
  exact lift_oneS 2 1 1 4 _ _ (cert2_good p k) C g (fun i j=>(he i j).mpr) w hw
    (fun i hi=>h i (decide_eq_true hi))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem rescue0 (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (g:Fin 13 ↪ Fin 23) (he:∀ i j,edge 2 4 0 4 1 i j=true↔C.Adj (g i) (g j))
    (w:Fin 23) (hw:∀ i,g i≠w) (h:C.Adj w (g 0)∨C.Adj w (g 2)):H4Attachment.target 0 ⊑ Cᶜ := by
  obtain ⟨p,k,he'⟩:=mask0_cover _ (bits_independent 4 4 1 C ht g he w) (by simpa only [decide_eq_true_eq] using h)
  exact lift_oneS 0 4 4 1 _ _ (cert0_good p k) C g (fun i j=>(he i j).mpr) w hw
    (fun i hi=>he' i (decide_eq_true hi))
end H4B3
open Finset SimpleGraph
namespace H4B3
def alphaBad (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat):Prop :=
  Function.Injective (fun i:Fin 11=>Fin.ofNat 13 (n/16^i.val%16)) ∧
    ∀ i j:Fin 11,edge e a b c q (Fin.ofNat 13 (n/16^i.val%16)) (Fin.ofNat 13 (n/16^j.val%16))=false
instance (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat):Decidable (alphaBad e a b c q n):=by unfold alphaBad;infer_instance
def exceptional (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6):Prop :=
  (m=2 ∧ e=2 ∧ a=1 ∧ b=0 ∧ c=1 ∧ q=4) ∨
  (m=0 ∧ e=2 ∧ a=4 ∧ b=0 ∧ c=4 ∧ q=1)
instance (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6):Decidable (exceptional m e a b c q):=by unfold exceptional;infer_instance
structure Row where
  b:Fin 11
  c:Fin 11
  q:Fin 6
  maps:Fin 4→Nat
  ai:Nat
def rowCheck (e:Fin 3) (a:Fin 11) (r:Row):Prop :=
  alphaBad e a r.b r.c r.q r.ai ∨ ∀ m:Fin 4,good m e a r.b r.c r.q (r.maps m) ∨ exceptional m e a r.b r.c r.q
instance (e:Fin 3) (a:Fin 11) (r:Row):Decidable (rowCheck e a r):=by unfold rowCheck;infer_instance
def keys (rs:List Row):List (Fin 11×Fin 11×Fin 6):=rs.map (fun r=>(r.b,r.c,r.q))
def rows0_2_p0 : List Row := [⟨2,2,0,![135969076634193,185241054700113,223927842842193,135969071703633],0⟩,
⟨2,2,1,![134431596175953,79662175314513,223491467454033,127795841214033],0⟩,
⟨2,2,2,![134397118997073,62104231567953,74190386790993,135013525366353],0⟩,
⟨2,3,0,![180754178605938,223906933315623,223906901858418,182818533095538],0⟩,
⟨2,3,1,![197246852565618,215756363618343,215735034538098,200341992351858],0⟩,
⟨2,4,0,![163161993605763,203979910128243,223489003444338,74018504546343],0⟩,
⟨2,4,1,![170858440848003,80864672588403,74310636446343,59147096070183],0⟩,
⟨2,5,0,![100784769810736,182904596939056,74310636446343,74018238141063],0⟩,
⟨2,6,0,![100784769810736,182904596939056,223928981460016,100784770782256],0⟩,
⟨3,2,0,![180973488268113,223907788826133,223907710182993,186129969526353],0⟩]
def rows0_2_p10 : List Row := [⟨3,2,1,![197466162227793,215756383421973,215747920369233,203653428782673],0⟩,
⟨3,3,0,![74320864323093,198153360348693,198156002760273,203721619748433],0⟩,
⟨3,3,1,![74320864323093,60936094818648,74266339349073,221245077960273],0⟩,
⟨3,4,0,![215938531731768,81998571246213,215734984272258,77196697250088],0⟩,
⟨3,5,0,![186105437317201,223927842833941,111752834757272,111260129272472],0⟩,
⟨4,2,0,![128269945622883,201643516330323,223489336776273,74297742423573],0⟩,
⟨4,2,1,![135966392865123,78528278790483,74190378664293,63545157514773],0⟩,
⟨4,3,0,![216230811604533,78493942161753,215751426811473,81611937510933],0⟩,
⟨4,4,0,![200399026360997,78493942161753,148867941874322,81611937510933],0⟩,
⟨5,2,0,![186400619446832,153552754655792,74194640142693,74365677367653],0⟩]
def rows0_2_p20 : List Row := [⟨5,3,0,![130030299035042,167633703668522,167633735125922,127970975701922],0⟩,
⟨6,2,0,![203992269668912,154720448889392,186398993490992,203992262779952],0⟩]
def rows0_2 : List Row := rows0_2_p0++rows0_2_p10++rows0_2_p20
def rows0_3_p0 : List Row := [⟨2,2,0,![153544083862113,186392105939553,223910664087393,153544077944673],0⟩,
⟨2,2,1,![153123194303073,80830306873953,216894684014433,145392332777313],0⟩,
⟨2,3,0,![92866263880578,223563621210408,223563574024578,95961409534338],0⟩,
⟨2,3,1,![214911936666498,92615625828648,92594312477058,219036106013058],0⟩,
⟨2,4,0,![180827194753683,99595041813123,216891951573378,74087241460008],0⟩,
⟨2,5,0,![186324746979376,223928698344451,74381788689048,74087235560088],0⟩,
⟨3,2,0,![93085573542753,223564476720918,223564382349153,99272845965153],0⟩,
⟨3,2,1,![215131246328673,92615645632278,92607198308193,222347542443873],0⟩,
⟨3,3,0,![74393872545558,92604540167958,92607198308193,99272578578273],0⟩,
⟨3,4,0,![92866261756473,83164941193878,92594262211218,78298625915433],0⟩]
def rows0_3_p10 : List Row := [⟨4,2,0,![145935146770803,97258648015203,216892284905313,74366479337238],0⟩,
⟨4,3,0,![93158541629238,79660312109418,92610704750433,82713866176278],0⟩,
⟨5,2,0,![149306658604592,186400698082307,74265792385398,74434674786678],0⟩]
def rows0_3 : List Row := rows0_3_p0++rows0_3_p10
def rows0_4_p0 : List Row := [⟨2,2,0,![170861393052273,117191592870513,223635787294833,170861386147953],0⟩,
⟨2,2,1,![171813282480753,81996928483953,111341854074993,162987220019313],0⟩,
⟨2,3,0,![92939279049618,218066348349993,218066285435538,97065210952338],0⟩,
⟨2,4,0,![198492295631523,100761679151763,111338853202578,74154368154153],0⟩,
⟨3,2,0,![93158588711793,218067203860503,218067093760113,100376647383153],0⟩,
⟨3,3,0,![74466786396183,92608735590423,92609899509873,100376647383153],0⟩,
⟨4,2,0,![163600247648643,98425285353843,111339186534513,74433606031383],0⟩]
def rows0_4 : List Row := rows0_4_p0
def rows0_5_p0 : List Row := [⟨2,2,0,![184055533638273,118359756870273,219237741898113,184055525747073],0⟩,
⟨2,3,0,![93012210660258,130105703406378,130105624763298,98167675435938],0⟩,
⟨3,2,0,![93231520322433,130106558916888,130106433087873,101479111866753],0⟩]
def rows0_5 : List Row := rows0_5_p0
def rows0_6_p0 : List Row := [⟨2,2,0,![201646646993553,119526914237073,148868998834833,201646638115473],0⟩]
def rows0_6 : List Row := rows0_6_p0
def rows1_1_p0 : List Row := [⟨1,2,0,![83192584560978,204826058383698,223928978249298,83192584541778],0⟩,
⟨1,2,1,![79894096077138,185034895483218,205165276960338,83192501966418],0⟩,
⟨1,2,2,![79937035264338,61889081467218,223444221564498,82715861259858],0⟩,
⟨1,2,3,![79421639188818,61889081467218,111621026584336,82236703970898],0⟩,
⟨1,3,0,![83192584560978,223928928114213,223928912385618,83192580609618],0⟩,
⟨1,3,1,![80967842160978,223903431988773,223903494903378,81612041033298],0⟩,
⟨1,3,2,![80516618936658,60931570156113,214708545679653,81066571798098],0⟩,
⟨1,4,0,![128272612545123,184072823472723,223927842838098,223927590811173],0⟩,
⟨1,4,1,![128344838460003,201664489423443,223435628316453,197541727663653],0⟩,
⟨1,4,2,![188450876455233,130453402629136,130105510368016,64645855539813],0⟩]
def rows1_1_p10 : List Row := [⟨1,5,0,![223928981468176,184048418521683,179709103800933,179502949561893],0⟩,
⟨1,5,1,![171007450690576,167915074237456,167627311522576,57975914394213],0⟩,
⟨1,6,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨1,6,1,![172106425512976,167983256908816,167626774721296,186398993498896],0⟩,
⟨1,7,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨1,8,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨2,2,0,![118376956645953,184072827785793,223928915469633,118376952702273],0⟩,
⟨2,2,1,![116152214245953,184047059358273,223903497987393,116796413125953],0⟩,
⟨2,2,2,![115700991021633,60931570160193,214854574371393,116250943890753],0⟩,
⟨2,3,0,![186178721248098,223928122873638,223928107145058,182058323818338],0⟩]
def rows1_1_p20 : List Row := [⟨2,3,1,![179581651482978,223448380491558,223427035682658,181646006982498],0⟩,
⟨2,3,2,![188377593575778,62095239746148,92598616817702,181193147979618],0⟩,
⟨2,4,0,![152093861831283,202837431980643,223901302409058,179502883505958],0⟩,
⟨2,4,1,![152093861831283,220429349589603,214974825075318,57976716363558],0⟩,
⟨2,5,0,![223928980488961,97251157054052,197382907466358,197094535692918],0⟩,
⟨2,5,1,![172106425516801,186399109493776,167622486635521,74541847642742],0⟩,
⟨2,6,0,![223928980488961,223928981468176,205143886095361,223928981468161],0⟩,
⟨2,7,0,![223928980488961,223928981468176,205143886095361,223928981468161],0⟩,
⟨3,2,0,![186398030910273,223928978384148,223928915469633,185369760249153],0⟩,
⟨3,2,1,![179800961145153,223448400295188,223439921513793,184957443413313],0⟩]
def rows1_1_p30 : List Row := [⟨3,2,2,![188596903237953,59758777737543,111371917396082,184492504814913],0⟩,
⟨3,3,0,![179800966075668,204746134029588,204748760712513,203029861512513],0⟩,
⟨3,3,1,![214985320338708,59763291857223,214930526929473,202548825204033],0⟩,
⟨3,4,0,![223562080790583,203975624561268,223426985416818,199238191847463],0⟩,
⟨3,4,1,![162026410242692,63272495944308,111363321014567,58048121247783],0⟩,
⟨3,5,0,![100784769810691,98419388883572,92980861379207,92568551856167],0⟩,
⟨3,6,0,![100784769810691,181736365842691,205143885050881,223928963777296],0⟩,
⟨4,2,0,![117201813848403,200501038182723,223901635740993,179782121383188],0⟩,
⟨4,2,1,![117201813848403,218092955791683,214854567293268,62374777808148],0⟩,
⟨4,3,0,![223854360663348,200470995476808,223443427956033,203653432108308],0⟩]
def rows1_1_p40 : List Row := [⟨4,3,1,![66333465874562,59767866859848,130106558908802,62447255381268],0⟩,
⟨4,4,0,![179657537258132,218062913085768,219237490231682,221245349717268],0⟩,
⟨4,5,0,![223928698344496,99587537154692,93048255459992,92567227509032],0⟩,
⟨5,2,0,![65454334058642,202549690146962,197266911162708,197441974919508],0⟩,
⟨5,2,1,![66406759243922,118977158946962,130139735394962,60909159123602],0⟩,
⟨5,3,0,![62082774245522,220410529122857,220410544851602,62082767325842],0⟩,
⟨5,4,0,![197248650613412,118358681895572,148868747168402,148868998150697],0⟩,
⟨6,2,0,![63255310807202,167365318062242,221583356660642,63255310764962],0⟩,
⟨6,3,0,![62081969991842,167633971055402,167633986784162,62081962085282],0⟩,
⟨7,2,0,![63254773940402,167364781195442,186398984572082,63254773894322],0⟩]
def rows1_1 : List Row := rows1_1_p0++rows1_1_p10++rows1_1_p20++rows1_1_p30++rows1_1_p40
def rows1_2_p0 : List Row := [⟨1,2,0,![100784767463778,204894774718818,223928927983458,100784767440738],0⟩,
⟨1,2,1,![98564318982498,186181651820898,204825975658338,100763214288738],0⟩,
⟨1,2,2,![98147714494818,63061868704098,215752221464418,92615778768738],0⟩,
⟨1,3,0,![100784704549218,223927871215398,223927839758178,100784699610978],0⟩,
⟨1,3,1,![99247224090978,223491401455398,223491464370018,92611469121378],0⟩,
⟨1,3,2,![99212746912098,62104231563873,74044358099238,99829153273698],0⟩,
⟨1,4,0,![146942836433523,185219580793443,223906637551458,223906133804838],0⟩,
⟨1,4,1,![146560064250483,79691982672483,215743628154918,74469457626918],0⟩,
⟨1,5,0,![223928979436816,79667829379683,74224724841078,74018570602278],0⟩,
⟨1,5,1,![172106424464656,186399109436161,167631076504336,59148700582518],0⟩]
def rows1_2_p10 : List Row := [⟨1,6,0,![223928979436816,223928981410561,205152475964176,223928981410576],0⟩,
⟨1,7,0,![223928979436816,223928981410561,205152475964176,223928981410576],0⟩,
⟨2,2,0,![135969076634193,185241054700113,223927842842193,135969071703633],0⟩,
⟨2,2,1,![134431596175953,79662175314513,223491467454033,127795841214033],0⟩,
⟨2,2,2,![134397118997073,62104231567953,74190386790993,135013525366353],0⟩,
⟨2,3,0,![180754178605938,223906933315623,223906901858418,182818533095538],0⟩,
⟨2,3,1,![197246852565618,215756363618343,215735034538098,200341992351858],0⟩,
⟨2,4,0,![163161993605763,203979910128243,223489003444338,74018504546343],0⟩,
⟨2,4,1,![170858440848003,80864672588403,74310636446343,59147096070183],0⟩,
⟨2,5,0,![223928979436816,182904596754691,74310636446343,74018238141063],0⟩]
def rows1_2_p20 : List Row := [⟨2,6,0,![223928979436816,182904596754691,205152472757776,223928981410576],0⟩,
⟨3,2,0,![180973488268113,223907788826133,223907710182993,186129969526353],0⟩,
⟨3,2,1,![197466162227793,215756383421973,215747920369233,203653428782673],0⟩,
⟨3,3,0,![74320864323093,198153360348693,198156002760273,203721619748433],0⟩,
⟨3,3,1,![74320864323093,60936094818648,74266339349073,221245077960273],0⟩,
⟨3,4,0,![215938531731768,81998571246213,215734984272258,77196697250088],0⟩,
⟨3,5,0,![118376956711171,182904596754691,111752834757272,111260129272472],0⟩,
⟨4,2,0,![128269945622883,201643516330323,223489336776273,74297742423573],0⟩,
⟨4,2,1,![135966392865123,78528278790483,74190378664293,63545157514773],0⟩,
⟨4,3,0,![216230811604533,78493942161753,215751426811473,81611937510933],0⟩]
def rows1_2_p30 : List Row := [⟨4,4,0,![200399026360997,78493942161753,148867941874322,81611937510933],0⟩,
⟨5,2,0,![186400619446832,153552754655792,74194640142693,74365677367653],0⟩,
⟨5,3,0,![130030299035042,167633703668522,167633735125922,127970975701922],0⟩,
⟨6,2,0,![203992269668912,154720448889392,186398993490992,203992262779952],0⟩]
def rows1_2 : List Row := rows1_2_p0++rows1_2_p10++rows1_2_p20++rows1_2_p30
def rows1_3_p0 : List Row := [⟨1,2,0,![118376903180658,204963443868018,223928122742898,118376903153778],0⟩,
⟨1,2,1,![116912419340658,99388952772978,199332713601138,118011804063858],0⟩,
⟨1,2,2,![116837551014258,64234545840498,92611500447858,110210398623858],0⟩,
⟨1,3,0,![118359711777138,223910708189223,223910661003378,118359705852018],0⟩,
⟨1,3,1,![117938822218098,216894618015783,216894680930418,110207960684658],0⟩,
⟨1,4,0,![165290937774723,98426882728563,223563309717618,223562554251303],0⟩,
⟨1,4,1,![165256208937603,80864660791923,92602907076903,74540610852903],0⟩,
⟨1,5,0,![83192582713366,80840356110963,74293461754503,74087307515943],0⟩,
⟨1,6,0,![83192582713366,180568134733846,205156768838416,223928945948161],0⟩,
⟨2,2,0,![153544083862113,186392105939553,223910664087393,153544077944673],0⟩]
def rows1_3_p10 : List Row := [⟨2,2,1,![153123194303073,80830306873953,216894684014433,145392332777313],0⟩,
⟨2,3,0,![92866263880578,223563621210408,223563574024578,95961409534338],0⟩,
⟨2,3,1,![214911936666498,92615625828648,92594312477058,219036106013058],0⟩,
⟨2,4,0,![180827194753683,99595041813123,216891951573378,74087241460008],0⟩,
⟨2,5,0,![83192582713366,180568134733846,74381788689048,74087235560088],0⟩,
⟨3,2,0,![93085573542753,223564476720918,223564382349153,99272845965153],0⟩,
⟨3,2,1,![215131246328673,92615645632278,92607198308193,222347542443873],0⟩,
⟨3,3,0,![74393872545558,92604540167958,92607198308193,99272578578273],0⟩,
⟨3,4,0,![92866261756473,83164941193878,92594262211218,78298625915433],0⟩,
⟨4,2,0,![145935146770803,97258648015203,216892284905313,74366479337238],0⟩]
def rows1_3_p20 : List Row := [⟨4,3,0,![93158541629238,79660312109418,92610704750433,82713866176278],0⟩,
⟨5,2,0,![149306658604592,186400698082307,74265792385398,74434674786678],0⟩]
def rows1_3 : List Row := rows1_3_p0++rows1_3_p10++rows1_3_p20
def rows1_4_p0 : List Row := [⟨1,2,0,![135956204327298,205019278446978,223915237906818,135956204296578],0⟩,
⟨1,2,1,![135604033196418,100557100061058,111376079460738,130106433083778],0⟩,
⟨1,3,0,![135677020967298,223635847125288,223635784210818,135677014055298],0⟩,
⟨1,3,1,![136628910395778,111341788076328,111341850990978,127802847926658],0⟩,
⟨1,4,0,![183982552613523,99595030999683,218066021128578,218065013942568],0⟩,
⟨1,5,0,![223928413062001,82012782572163,74360588448408,74154434210088],0⟩,
⟨2,2,0,![170861393052273,117191592870513,223635787294833,170861386147953],0⟩,
⟨2,2,1,![171813282480753,81996928483953,111341854074993,162987220019313],0⟩,
⟨2,3,0,![92939279049618,218066348349993,218066285435538,97065210952338],0⟩,
⟨2,4,0,![198492295631523,100761679151763,111338853202578,74154368154153],0⟩]
def rows1_4_p10 : List Row := [⟨3,2,0,![93158588711793,218067203860503,218067093760113,100376647383153],0⟩,
⟨3,3,0,![74466786396183,92608735590423,92609899509873,100376647383153],0⟩,
⟨4,2,0,![163600247648643,98425285353843,111339186534513,74433606031383],0⟩]
def rows1_4 : List Row := rows1_4_p0++rows1_4_p10
def rows1_5_p0 : List Row := [⟨1,2,0,![153342231945618,201789463044498,223709079542418,153342231911058],0⟩,
⟨1,2,1,![154294388760978,101723989057938,111379033365138,147697278065298],0⟩,
⟨1,3,0,![148871161553298,219237817457193,219237738814098,148871153654418],0⟩,
⟨1,4,0,![202672909161123,100761920979603,130105360456338,130104101550633],0⟩,
⟨2,2,0,![184055533638273,118359756870273,219237741898113,184055525747073],0⟩,
⟨2,3,0,![93012210660258,130105703406378,130105624763298,98167675435938],0⟩,
⟨3,2,0,![93231520322433,130106558916888,130106433087873,101479111866753],0⟩]
def rows1_5 : List Row := rows1_5_p0
def rows1_6_p0 : List Row := [⟨1,2,0,![167635883110818,149081624392098,220410544724898,167635883072418],0⟩,
⟨1,3,0,![166462274908578,148869090122538,148868995750818,166462266022818],0⟩,
⟨2,2,0,![201646646993553,119526914237073,148868998834833,201646638115473],0⟩]
def rows1_6 : List Row := rows1_6_p0
def rows1_7_p0 : List Row := [⟨1,2,0,![185227263852978,149149538566578,167633986657458,185227263810738],0⟩]
def rows1_7 : List Row := rows1_7_p0
def rows2_1_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![118376956642578,204963497329938,223928978396178,118376956646418],0⟩,
⟨0,1,2,![115078468158738,185172334429458,205165277107218,118376874071058],0⟩,
⟨0,1,3,![115121407345938,62026520413458,223444221711378,117900233364498],0⟩,
⟨0,1,4,![114606011270418,62026520413458,0,117421076075538],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![135969140590098,223928978334753,223928915420178,135969138631698],0⟩,
⟨0,2,2,![133744398190098,223903482209313,223903497937938,134388599055378],0⟩,
⟨0,2,3,![133293174965778,58595107959318,214906114168353,133843129820178],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩]
def rows2_1_p10 : List Row := [⟨0,3,1,![97486285247043,181736365842963,223928914375698,223927656207393],0⟩,
⟨0,3,2,![97558511161923,199328031793683,223427042960673,197541793059873],0⟩,
⟨0,3,3,![188296255527303,81964188645136,111371917751056,64645323248193],0⟩,
⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨0,4,1,![109648576266842,181735308091923,179601701298753,179876576056353],0⟩,
⟨0,4,2,![169686314215472,118291037829136,130136513544976,63473052963393],0⟩,
⟨0,5,0,![0,0,0,0],13995561342001⟩,
⟨0,5,1,![188599636343056,203030726457616,223782380409616,197540591395412],0⟩,
⟨0,5,2,![189552061528336,119458195257616,130139735888656,184054461469456],0⟩,
⟨0,6,0,![0,0,0,0],13995561342001⟩]
def rows2_1_p20 : List Row := [⟨0,6,1,![203992799132176,167915073845776,221583357223696,203992799159056],0⟩,
⟨0,7,0,![0,0,0,0],13995561342001⟩,
⟨0,7,1,![221584448305936,167983256451856,186398985204496,221584448336656],0⟩,
⟨0,8,0,![0,0,0,0],13995561342001⟩,
⟨0,9,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![223928981341473,223928981341473,205152476083233,223928981345313],0⟩,
⟨1,1,1,![201939836355873,205032212808993,205152471966753,223928915481633],0⟩,
⟨1,1,2,![201914088572193,205006465025313,204740177126433,204757339100193],0⟩,
⟨1,1,3,![219055034615073,214931866010913,214910408885793,63474389898273],0⟩,
⟨1,2,0,![223928981345298,223928978392353,205148181116178,223928978392338],0⟩]
def rows2_1_p30 : List Row := [⟨1,2,1,![203039267312658,223927657186593,205148098295058,205165340017938],0⟩,
⟨1,2,2,![202561871631378,223448499897633,223427042899218,62301851239698],0⟩,
⟨1,2,3,![151989302925138,59758777758228,111621026584336,152605443912978],0⟩,
⟨1,3,0,![118376956645908,182904596689428,205148181116178,223928981345313],0⟩,
⟨1,3,1,![116152214245908,182878828261908,204735126078738,179876576056353],0⟩,
⟨1,3,2,![115700991021588,59763339063828,214708545679653,63474389771553],0⟩,
⟨1,4,0,![223928978384193,182904596689428,205147174483218,223927657063713],0⟩,
⟨1,4,1,![127245326766692,59758774809108,197266919158353,197541793916193],0⟩,
⟨1,4,2,![188450893232432,130453402629136,130105510368016,64645855928853],0⟩,
⟨1,5,0,![223928981468176,184043855118932,180804319412837,180529446745637],0⟩]
def rows2_1_p40 : List Row := [⟨1,5,1,![171007450690576,167915074237456,167627311522576,74468572033637],0⟩,
⟨1,6,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨1,6,1,![172106425512976,167983256908816,167626774721296,186398993498896],0⟩,
⟨1,7,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨1,8,0,![223928981468176,223928981468176,205148181123856,223928981472016],0⟩,
⟨2,1,0,![223928980293153,223928978334738,205156770984993,223928978334753],0⟩,
⟨2,1,1,![203039266260513,223927657128978,205156688163873,205165339960353],0⟩,
⟨2,1,2,![202561870579233,223448499840018,223435632768033,62301851182113],0⟩,
⟨2,1,3,![151989335435073,58590546653478,92813365113392,152605445944353],0⟩,
⟨2,2,0,![223928913446433,184072827908628,205156768823073,223928915420193],0⟩]
def rows2_1_p50 : List Row := [⟨2,2,1,![204756330432033,184047027716628,204743713785633,204757339038753],0⟩,
⟨2,2,2,![221254021293633,60931522789908,214983419132193,63474389836833],0⟩,
⟨2,3,0,![135969059987988,184072822686228,205147174483218,223927657128993],0⟩,
⟨2,3,1,![135491664306708,60927008670228,223427042956818,197541793981473],0⟩,
⟨2,3,2,![134397135753828,60927008670228,92598616817702,64645054624038],0⟩,
⟨2,4,0,![223903495956033,184047059173908,204735127180818,223902441959718],0⟩,
⟨2,4,1,![144429760406132,60931569975828,214930258428513,215205133185318],0⟩,
⟨2,5,0,![223928980488961,97251157054052,92912125448822,92568534353702],0⟩,
⟨2,5,1,![172106425516801,186399109493776,167622486635521,74541847642742],0⟩,
⟨2,6,0,![223928980488961,223928981468176,205143886095361,223928981468161],0⟩]
def rows2_1_p60 : List Row := [⟨2,7,0,![223928980488961,223928981468176,205143886095361,223928981468161],0⟩,
⟨3,1,0,![100784769548583,181736365580583,205161064903713,223928963516178],0⟩,
⟨3,1,1,![98560027148583,181710597153063,204748009866273,179876558227218],0⟩,
⟨3,1,2,![98108803924263,58595107954983,214910409138708,63474388915218],0⟩,
⟨3,2,0,![100784685990183,181736360665383,205159520286753,223927621666578],0⟩,
⟨3,2,1,![100307290308903,58590546649383,223439925642273,197541758519058],0⟩,
⟨3,2,2,![99212811903303,58590546649383,111371917396082,64645858021908],0⟩,
⟨3,3,0,![100759016841543,182878796783943,204747203450913,223903462486548],0⟩,
⟨3,3,1,![101407288467783,59763291857223,214930526929473,215206153712148],0⟩,
⟨3,4,0,![101926711075143,203975624561268,223628840419698,199238191847463],0⟩]
def rows2_1_p70 : List Row := [⟨3,4,1,![162026410242692,63272495944308,111363321014567,58048121247783],0⟩,
⟨3,5,0,![100784769810691,98419388883572,92980861379207,92568551856167],0⟩,
⟨3,6,0,![100784769810691,181736365842691,205143885050881,223928963777296],0⟩,
⟨4,1,0,![223928693101698,181736364532008,205164084802593,223927639495698],0⟩,
⟨4,1,1,![205019278836272,58590542651688,197198183162178,197541776348178],0⟩,
⟨4,1,2,![116911102329392,111619702690352,92957970174512,64645591617828],0⟩,
⟨4,2,0,![223902929589378,181710595121448,204751767966753,223903480304148],0⟩,
⟨4,2,1,![65308321288322,58595105923368,214793859916098,215206171529748],0⟩,
⟨4,3,0,![172294603608708,200470995476808,223765554631233,203653432108308],0⟩,
⟨4,3,1,![66333465874562,59767866859848,130106558908802,62447255381268],0⟩]
def rows2_1_p80 : List Row := [⟨4,4,0,![179657537258132,218062913085768,219237490231682,221245349717268],0⟩,
⟨4,5,0,![223928698344496,99587537154692,93048255459992,92567227509032],0⟩,
⟨5,1,0,![223924400198192,205165343097392,205165343097392,223924400198192],0⟩,
⟨5,1,1,![153342232400432,149081624912432,149081624912432,220410553209392],0⟩,
⟨5,2,0,![65454334058642,202549690146962,223782379915922,65454334020242],0⟩,
⟨5,2,1,![66406759243922,118977158946962,130139735394962,60909159123602],0⟩,
⟨5,3,0,![62082774245522,220410529122857,220410544851602,62082767325842],0⟩,
⟨5,4,0,![197248650613412,118358681895572,148868747168402,148868998150697],0⟩,
⟨6,1,0,![223855680725552,204134550946352,204134550946352,223855680725552],0⟩,
⟨6,1,1,![154440938791472,149149539152432,149149539152432,167633996194352],0⟩]
def rows2_1_p90 : List Row := [⟨6,2,0,![63255310807202,167365318062242,221583356660642,63255310764962],0⟩,
⟨6,3,0,![62081969991842,167633971055402,167633986784162,62081962085282],0⟩,
⟨7,1,0,![222756169101872,186611084378672,186611084378672,222756169101872],0⟩,
⟨7,2,0,![63254773940402,167364781195442,186398984572082,63254773894322],0⟩,
⟨8,1,0,![205163983061552,186679535419952,186679535419952,205163983061552],0⟩]
def rows2_1 : List Row := rows2_1_p0++rows2_1_p10++rows2_1_p20++rows2_1_p30++rows2_1_p40++rows2_1_p50++rows2_1_p60++rows2_1_p70++rows2_1_p80++rows2_1_p90
def rows2_2_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![135969139545618,205032213665298,223928928134418,135969139549458],0⟩,
⟨0,1,2,![133748691064338,186319090767378,204825975809298,135947586397458],0⟩,
⟨0,1,3,![133332086576658,63199307650578,215752221615378,127800150877458],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![153561260578578,223927921440033,223927842796818,153561257637138],0⟩,
⟨0,2,2,![152023780120338,223491451680033,223491467408658,145388027147538],0⟩,
⟨0,2,3,![151989302941458,59767769367063,74241926588193,152605711299858],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨0,3,1,![116156509196883,182883123229203,223907709093138,223906199266593],0⟩]
def rows2_2_p10 : List Row := [⟨0,3,2,![115773737013843,77355525108243,215735042864673,74469523088673],0⟩,
⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨0,4,1,![133328880161387,77354987385363,74121617306193,74396492064033],0⟩,
⟨0,4,2,![189552061528336,148871262278401,148871278007056,64645855928913],0⟩,
⟨0,5,0,![0,0,0,0],13995561342001⟩,
⟨0,5,1,![203992798149136,221583458476801,221583364104976,203992799159056],0⟩,
⟨0,6,0,![0,0,0,0],13995561342001⟩,
⟨0,6,1,![221584447322896,186399103169281,186398993068816,221584448336656],0⟩,
⟨0,7,0,![0,0,0,0],13995561342001⟩,
⟨0,8,0,![0,0,0,0],13995561342001⟩]
def rows2_2_p20 : List Row := [⟨1,1,0,![223928979248673,223928979248673,205156770919713,223928979252513],0⟩,
⟨1,1,1,![203039280944673,205100865246753,205156699895073,223927842858273],0⟩,
⟨1,1,2,![202601301235233,198478132631073,198147420222753,198164582196513],0⟩,
⟨1,1,3,![79421639185953,74267678430753,74246221305633,64644786382113],0⟩,
⟨1,2,0,![223928932066578,223928928130593,205152473003538,223928928130578],0⟩,
⟨1,2,1,![204117305222418,223906200245793,204808796997138,204826054448658],0⟩,
⟨1,2,2,![80520645469458,215756499801633,215735042803218,63474386818578],0⟩,
⟨1,3,0,![135969076634133,184072823603733,205152410088978,223927925433633],0⟩,
⟨1,3,1,![134431596175893,78493944218133,198142620833298,74396492064033],0⟩,
⟨1,3,2,![134397118997013,60936000471573,74044358099238,64644786255393],0⟩]
def rows2_2_p30 : List Row := [⟨1,4,0,![223907788826193,184051354010133,204808141616658,223906200122913],0⟩,
⟨1,4,1,![152020578951797,60931569910293,74194649186913,74469523944993],0⟩,
⟨1,5,0,![223928979436816,223928981410561,199577634640502,199220527727222],0⟩,
⟨1,5,1,![172106424464656,186399109436161,167631076504336,167661218845456],0⟩,
⟨1,6,0,![223928979436816,223928981410561,205152475964176,223928981410576],0⟩,
⟨1,7,0,![223928979436816,223928981410561,205152475964176,223928981410576],0⟩,
⟨2,1,0,![223928931014433,223928928072978,205161062872353,223928928072993],0⟩,
⟨2,1,1,![204117304170273,223906200188178,204817386865953,204826054391073],0⟩,
⟨2,1,2,![80520644417313,215756499744018,215743632672033,63474386760993],0⟩,
⟨2,2,0,![223927840823073,185241054884373,205160997795873,223927842796833],0⟩]
def rows2_2_p40 : List Row := [⟨2,2,1,![198163825186593,79662159401493,198151208540193,198164582135073],0⟩,
⟨2,2,2,![81620625860433,62104325755413,74319231552033,64644786320673],0⟩,
⟨2,3,0,![153539772314133,185219579023893,204808141616658,223906200188193],0⟩,
⟨2,3,1,![145391833477653,62099795907093,215735042860818,74469524010273],0⟩,
⟨2,4,0,![223491465422673,79662175130133,198142621935378,223490411430183],0⟩,
⟨2,4,1,![170712177078917,62104231383573,74266070848113,74540945604903],0⟩,
⟨2,5,0,![223928979436816,182904596754691,111685440676487,111259866010247],0⟩,
⟨2,6,0,![223928979436816,182904596754691,205152472757776,223928981410576],0⟩,
⟨3,1,0,![118376889536808,182904592494888,205165293876513,223927907604498],0⟩,
⟨3,1,1,![116839409078568,77325713109288,198155504620833,74396474234898],0⟩]
def rows2_2_p50 : List Row := [⟨3,1,2,![116804931899688,59767769362728,74246221558293,64644785399058],0⟩,
⟨3,2,0,![118355398316328,182883117003048,204820487420193,223906164725778],0⟩,
⟨3,2,1,![110207459479848,59763333886248,215747925546273,74469488547858],0⟩,
⟨3,3,0,![117938903916888,78493928464728,198154698205473,223491431957013],0⟩,
⟨3,3,1,![110207962784088,60936094818648,74266339349073,74541966131733],0⟩,
⟨3,4,0,![119038147109208,81998571246213,216001264832898,77196697250088],0⟩,
⟨3,5,0,![118376956711171,182904596754691,111752834757272,111260129272472],0⟩,
⟨4,1,0,![223907503543698,182883121852713,204825051936033,223906182554898],0⟩,
⟨4,1,1,![170934469804592,59763337752873,74125913190738,74469506376978],0⟩,
⟨4,2,0,![223490899056018,77325711077673,198159262721313,223491449774613],0⟩]
def rows2_2_p60 : List Row := [⟨4,2,1,![171959881777712,59767767331113,74129672335698,74541983949333],0⟩,
⟨4,3,0,![189406039642773,78493942161753,216137979044433,81611937510933],0⟩,
⟨4,4,0,![200399026360997,78493942161753,148867941874322,81611937510933],0⟩,
⟨5,1,0,![188672668680752,204134550946352,223855681086512,188672668673072],0⟩,
⟨5,1,1,![189625362235952,137054962532912,148900438221872,185227272725552],0⟩,
⟨5,2,0,![186400619446832,153552754655792,221583364465712,186400613540912],0⟩,
⟨5,3,0,![130030299035042,167633703668522,167633735125922,127970975701922],0⟩,
⟨6,1,0,![205165343097392,186611084378672,222756169524272,205165343089712],0⟩,
⟨6,2,0,![203992269668912,154720448889392,186398993490992,203992262779952],0⟩,
⟨7,1,0,![222757260706352,186679535419952,205163983545392,222757260698672],0⟩]
def rows2_2 : List Row := rows2_2_p0++rows2_2_p10++rows2_2_p20++rows2_2_p30++rows2_2_p40++rows2_2_p50++rows2_2_p60
def rows2_3_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![153561275262738,205100882814738,223928122897938,153561275266578],0⟩,
⟨0,1,2,![152096791422738,99526391719698,199332713756178,153196176176658],0⟩,
⟨0,1,3,![152021923096338,64371984787218,92611500602898,145394770736658],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![171136267806738,223910758417953,223910664046098,171136263882258],0⟩,
⟨0,2,2,![170715378247698,216894668244513,216894683973138,162984518714898],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨0,3,1,![134504610599523,96090425229843,223564381263378,223562619778593],0⟩,
⟨0,3,2,![134469881762403,78528203293203,92594321852193,74540676380193],0⟩]
def rows2_3_p10 : List Row := [⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨0,4,1,![83046570790966,78527782552083,74194649186913,74469523944993],0⟩,
⟨0,5,0,![0,0,0,0],13995561342001⟩,
⟨0,5,1,![84145545613366,145374606741526,186400613118736,186399103599361],0⟩,
⟨0,6,0,![0,0,0,0],13995561342001⟩,
⟨0,7,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![223928945698593,223928945698593,205161063790113,223928945702433],0⟩,
⟨1,1,1,![204121612773153,205152404924193,204886117025313,223910664107553],0⟩,
⟨1,1,2,![98147714492193,92993753736993,92598616819233,92615778792993],0⟩,
⟨1,2,0,![223928127813138,223928122894113,205156717704978,223928122894098],0⟩]
def rows2_3_p20 : List Row := [⟨1,2,1,![204873220584978,223562620757793,199315534944018,199332808124178],0⟩,
⟨1,2,2,![81624604177938,92615778789153,92594321790738,64645050689298],0⟩,
⟨1,3,0,![153544083862038,185223874843158,204881828263698,223910763394593],0⟩,
⟨1,3,1,![153123194302998,79662075777558,92594069088018,74469523944993],0⟩,
⟨1,4,0,![223564476720993,97258655945238,199315147994898,223562620634913],0⟩,
⟨1,4,1,![84145545621526,62104248029718,74265802478193,74540677236513],0⟩,
⟨1,5,0,![83192582713366,180568134733846,205156768838416,223928945948161],0⟩,
⟨1,6,0,![83192582713366,180568134733846,205156768838416,223928945948161],0⟩,
⟨2,1,0,![223928126760993,223928122836498,205165307573793,223928122836513],0⟩,
⟨2,1,1,![204873219532833,223562620700178,199324124812833,199332808066593],0⟩]
def rows2_3_p30 : List Row := [⟨2,1,2,![81624603125793,92615778731538,92602911659553,64645050631713],0⟩,
⟨2,2,0,![223910662072353,186392106185238,204890415970593,223910664046113],0⟩,
⟨2,2,1,![92615273441313,80830401061398,92602656794913,92615778731553],0⟩,
⟨2,3,0,![170788362093078,98426879975958,199315147994898,223562620700193],0⟩,
⟨2,3,1,![162988466602518,63272473043478,92594321848338,74540677301793],0⟩,
⟨2,4,0,![216894681983073,80830306689558,92594070190098,216893627994408],0⟩,
⟨2,5,0,![83192582713366,180568134733846,205154955790096,223928945948161],0⟩,
⟨3,1,0,![135951896764713,184055643734313,204894712051233,223910745565458],0⟩,
⟨3,1,1,![135531007205673,78493844668713,92606952875553,74469506115858],0⟩,
⟨3,2,0,![135603988095273,96090417955113,199327493798433,223562585237778],0⟩]
def rows2_3_p40 : List Row := [⟨3,2,1,![127804092604713,60936011022633,92607204533793,74540641839378],0⟩,
⟨3,3,0,![128934038085993,79662170120553,92606146460193,216894648521238],0⟩,
⟨3,4,0,![128934038085993,83164941193878,92924968329618,78298625915433],0⟩,
⟨4,1,0,![223564191438498,96090423787818,199332058314273,223562603066898],0⟩,
⟨4,1,1,![189625362235952,60936015872298,74197066482018,74540659668498],0⟩,
⟨4,2,0,![216894115616418,78493842637098,92610710976033,216894666338838],0⟩,
⟨4,3,0,![199301930619558,79660312109418,93061682541153,82713866176278],0⟩,
⟨5,1,0,![205165342114352,222756254065667,222756175422512,205165343089712],0⟩,
⟨5,2,0,![149306658604592,186400698082307,186400619439152,154462636565552],0⟩,
⟨6,1,0,![222757259723312,205164084798467,205163990426672,222757260698672],0⟩]
def rows2_3 : List Row := rows2_3_p0++rows2_3_p10++rows2_3_p20++rows2_3_p30++rows2_3_p40
def rows2_4_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![171140576409618,205156717393938,223915238065938,171140576413458],0⟩,
⟨0,1,2,![170788405278738,100694539008018,111376079619858,165290805200658],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![188453576997138,223635897358113,223635787257618,188453572089618],0⟩,
⟨0,2,2,![189405466425618,111341838309153,111341854037778,180579405960978],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨0,3,1,![153196225499763,97258573566483,218067092678418,218065079535393],0⟩,
⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨0,4,1,![0,79700477448723,74266070848113,74540945606433],0⟩]
def rows2_4_p10 : List Row := [⟨0,5,0,![0,0,0,0],13995561342001⟩,
⟨0,6,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![223928408832033,223928408832033,205165325203233,223928408835873],0⟩,
⟨1,1,1,![204946246563873,200823077959713,200492365551393,223635787319073],0⟩,
⟨1,1,2,![99245633402913,93060880496673,92601319069473,92618481043233],0⟩,
⟨1,2,0,![223915243964178,223915238062113,204954854307858,223915238062098],0⟩,
⟨1,2,1,![118011803109138,218065080514593,111358900807698,111376189716498],0⟩,
⟨1,3,0,![170861393052183,116023361774103,200488077834258,223635903317793],0⟩,
⟨1,3,1,![171813282480663,80828697387543,92598532945938,74540945606433],0⟩,
⟨1,4,0,![218067203860593,98426804216343,111358782289938,218065080391713],0⟩]
def rows2_4_p20 : List Row := [⟨1,5,0,![223928413062001,180568132702231,205159520305936,223928963777281],0⟩,
⟨2,1,0,![223915242912033,223915238004498,204963444176673,223915238004513],0⟩,
⟨2,1,1,![118011802056993,218065080456978,111367490676513,111376189658913],0⟩,
⟨2,2,0,![223635785283873,117191593177623,200496665541153,223635787257633],0⟩,
⟨2,2,1,![92619737299233,81997038400023,92607120652833,92618480981793],0⟩,
⟨2,3,0,![182882991116823,99595027264023,111358782289938,218065080456993],0⟩,
⟨2,4,0,![111341852043633,81996928299543,92598534048018,111340798058793],0⟩,
⟨3,1,0,![153269205954858,114855130665258,200500961621793,223635885488658],0⟩,
⟨3,1,1,![154221095383338,79660466278698,92611416733473,74540927777298],0⟩,
⟨3,2,0,![147698617119018,97258565243178,111371128093473,218065044994578],0⟩]
def rows2_4_p30 : List Row := [⟨3,3,0,![146524631409018,80828807455098,92610610318113,111341818585623],0⟩,
⟨4,1,0,![218066918578098,97258572058923,111375692609313,218065062823698],0⟩,
⟨4,2,0,![111341285676978,79660464247083,92615174833953,111341836403223],0⟩,
⟨5,1,0,![101811031781447,164139603484727,205165343089712,205164084614147],0⟩]
def rows2_4 : List Row := rows2_4_p0++rows2_4_p10++rows2_4_p20++rows2_4_p30
def rows2_5_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![188526604028178,201926901991698,223709079705618,188526604032018],0⟩,
⟨0,1,2,![189478760843538,101861428005138,111379033528338,182881650186258],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![201647717583378,219237867694113,219237741864978,201647711692818],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨0,3,1,![171886582108803,98425463611923,130106432010258,130104167208993],0⟩,
⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨0,5,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![223919818901793,223919818901793,205032181217313,223919818905633],0⟩]
def rows2_5_p10 : List Row := [⟨1,1,1,![135677014083873,130523053328673,130127916410913,219237741926433],0⟩,
⟨1,2,0,![223709086586898,223709079701793,201660614457618,223709079701778],0⟩,
⟨1,2,1,![119109973678098,130104168188193,111361854716178,111379159353618],0⟩,
⟨1,3,0,![184055533638168,117191525773848,130123629738258,219237874636833],0⟩,
⟨1,4,0,![130106558916993,99593694196248,111363262920978,130104168065313],0⟩,
⟨2,1,0,![223709085534753,223709079644178,201669204326433,223709079644193],0⟩,
⟨2,1,1,![119109972625953,130104168130578,111370444584993,111379159296033],0⟩,
⟨2,2,0,![219237739891233,118359757238808,130132217445153,219237741864993],0⟩,
⟨2,3,0,![200473836102168,100761916260888,111363262920978,130104168130593],0⟩,
⟨3,1,0,![166463346540843,116023294665003,130136513525793,219237856807698],0⟩]
def rows2_5_p20 : List Row := [⟨3,2,0,![165289462104363,98425454240043,111375608724513,130104132668178],0⟩,
⟨4,1,0,![130106273634498,98425462038828,111380173240353,130104150497298],0⟩]
def rows2_5 : List Row := rows2_5_p0++rows2_5_p10++rows2_5_p20
def rows2_6_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![202820255193618,149219063339538,220410544892178,202820255197458],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,2,1,![219238830938898,148869140363553,148868998805778,219238824065298],0⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨0,4,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![223782379952673,223782379952673,202837452929313,223782379956513],0⟩,
⟨1,1,1,![136775452039713,130590699133473,130131137706273,148868998867233],0⟩,
⟨1,2,0,![220410552756498,220410544888353,148888351357458,220410544888338],0⟩,
⟨1,3,0,![201646646993433,118358683140633,130126852078098,148869148289313],0⟩]
def rows2_6_p10 : List Row := [⟨2,1,0,![220410551704353,220410544830738,148896941226273,220410544830753],0⟩,
⟨2,2,0,![148868996832033,119526914667033,130135439784993,148868998805793],0⟩,
⟨3,1,0,![184054459896108,117190452031788,130139735865633,148869130460178],0⟩]
def rows2_6 : List Row := rows2_6_p0++rows2_6_p10
def rows2_7_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,1,1,![220411635936018,149286977514258,167633986828818,220411635939858],0⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨0,3,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![221583356701473,221583356701473,167657375808033,221583356705313],0⟩,
⟨1,2,0,![167633995676178,167633986824993,148891841084178,167633986824978],0⟩,
⟨2,1,0,![167633994624033,167633986767378,148900430952993,167633986767393],0⟩]
def rows2_7 : List Row := rows2_7_p0
def rows2_8_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩,
⟨0,2,0,![0,0,0,0],13995561342001⟩,
⟨1,1,0,![186398984616993,186398984616993,167661133904673,186398984620833],0⟩]
def rows2_8 : List Row := rows2_8_p0
def rows2_9_p0 : List Row := [⟨0,1,0,![0,0,0,0],13995561342001⟩]
def rows2_9 : List Row := rows2_9_p0
def table : Fin 3→Fin 11→List Row := ![![[],[],rows0_2,rows0_3,rows0_4,rows0_5,rows0_6,[],[],[],[]],![[],rows1_1,rows1_2,rows1_3,rows1_4,rows1_5,rows1_6,rows1_7,[],[],[]],![[],rows2_1,rows2_2,rows2_3,rows2_4,rows2_5,rows2_6,rows2_7,rows2_8,rows2_9,[]]]
end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch

def swapIndex : Fin 10→Fin 13 := ![1,3,4,5,6,7,8,9,10,11]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem swap_inj:Function.Injective swapIndex:=by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem swap_indep : ∀ i j:Fin 10,edge 2 4 0 4 1 (swapIndex i) (swapIndex j)=false:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem swap_out (i:Fin 13) (h:∀ j:Fin 10,swapIndex j≠i):i=0∨i=2∨i=12:=by
  revert i
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem isolated_ends (i j:Fin 13) (hi:i=0∨i=2) (hj:j=0∨j=2∨j=12):
    edge 2 4 0 4 1 i j=false:=by
  revert i j
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem image_independent {n:Nat} (C:SimpleGraph (Fin 23)) (f:Fin n ↪ Fin 23)
    (h:∀ i j,¬C.Adj (f i) (f j)):C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23)):=by
  classical
  intro u hu v hv hne had
  change u∈univ.image f at hu
  change v∈univ.image f at hv
  obtain ⟨i,_,hi⟩:=mem_image.mp hu
  obtain ⟨j,_,hj⟩:=mem_image.mp hv
  rw [←hi,←hj] at had
  exact h i j had

set_option maxHeartbeats 1000000 in
theorem rescue0_all (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 23)) (hI:C.IsIndepSet (S : Set (Fin 23)))
    (g:Fin 13 ↪ Fin 23) (hg:univ.image g=univ\S)
    (he:∀ i j,edge 2 4 0 4 1 i j=true↔C.Adj (g i) (g j))
    (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
      3≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card):
    H4Attachment.target 0 ⊑ Cᶜ := by
  classical
  have hmem (i:Fin 13):g i∉S:=by
    have hh:g i∈univ.image g:=mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [hg] at hh;exact (mem_sdiff.mp hh).2
  by_cases hx:∃ w∈S,C.Adj w (g 0)∨C.Adj w (g 2)
  · obtain ⟨w,hw,h⟩:=hx
    exact rescue0 C ht g he w (fun i hh=>hmem i (hh.symm ▸ hw)) h
  have hno (w:Fin 23) (hw:w∈S):¬C.Adj w (g 0) ∧ ¬C.Adj w (g 2):=
    not_or.mp (fun h=>hx ⟨w,hw,h⟩)
  let y:Fin 10 ↪ Fin 23:=⟨g ∘ swapIndex,g.injective.comp swap_inj⟩
  let W:Finset (Fin 23):=univ.image y
  have hW:W.card=10:=by simp [W,card_image_of_injective _ y.injective]
  have hWi:C.IsIndepSet (W : Set (Fin 23)):=by
    change C.IsIndepSet ((univ.image y : Finset (Fin 23)) : Set (Fin 23))
    apply image_independent C y
    intro i j had
    change C.Adj (g (swapIndex i)) (g (swapIndex j)) at had
    exact Bool.noConfusion ((swap_indep i j).symm.trans ((he (swapIndex i) (swapIndex j)).mpr had))
  let U:=(univ : Finset (Fin 23))\W
  have hcases (v:Fin 23) (hv:v∈U):v∈S∨v=g 0∨v=g 2∨v=g 12:=by
    by_cases hs:v∈S
    · exact Or.inl hs
    have hT:v∈univ.image g:=by rw [hg];exact mem_sdiff.mpr ⟨mem_univ _,hs⟩
    obtain ⟨i,_,rfl⟩:=mem_image.mp hT
    have h:∀ j:Fin 10,swapIndex j≠i:=by
      intro j hj
      apply (mem_sdiff.mp hv).2
      exact mem_image.mpr ⟨j,mem_univ _,congrArg g hj⟩
    rcases swap_out i h with rfl|rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hend (i:Fin 13) (hi:i=0∨i=2) (v:Fin 23) (hv:v∈U):¬C.Adj (g i) v:=by
    intro h
    rcases hcases v hv with hvS|hv0|hv2|hv12
    · rcases hi with rfl|rfl
      · exact (hno v hvS).1 h.symm
      · exact (hno v hvS).2 h.symm
    · subst v
      exact Bool.noConfusion ((isolated_ends i 0 hi (Or.inl rfl)).symm.trans ((he i 0).mpr h))
    · subst v
      exact Bool.noConfusion ((isolated_ends i 2 hi (Or.inr (Or.inl rfl))).symm.trans ((he i 2).mpr h))
    · subst v
      exact Bool.noConfusion ((isolated_ends i 12 hi (Or.inr (Or.inr rfl))).symm.trans ((he i 12).mpr h))
  have hold (s:Fin 23) (hs:s∈S) (v:Fin 23) (hv:v∈U) (had:C.Adj s v):v=g 12:=by
    rcases hcases v hv with hvS|rfl|rfl|rfl
    · exact (hI hs hvS had.ne had).elim
    · exact ((hno s hs).1 had).elim
    · exact ((hno s hs).2 had).elim
    · rfl
  have hsub:U.filter (branch C U)⊆{g 12}:=by
    intro v hv
    obtain ⟨hvU,u,hu,z,hz,hn,ha,hb⟩:=mem_filter.mp hv
    rcases hcases v hvU with hvS|rfl|rfl|rfl
    · exact (hn ((hold v hvS u hu ha).trans (hold v hvS z hz hb).symm)).elim
    · exact (hend 0 (Or.inl rfl) u hu ha).elim
    · exact (hend 2 (Or.inr rfl) u hu ha).elim
    · simp
  have hh:=card_le_card hsub
  have hm:=hMin W hW hWi
  change 3≤(U.filter (branch C U)).card at hm
  simp at hh
  omega

set_option maxHeartbeats 1000000 in
theorem no_alphaBad (C:SimpleGraph (Fin 23))
    (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (g:Fin 13 ↪ Fin 23) (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (n:Nat)
    (he:∀ i j,C.Adj (g i) (g j)→edge e a b c q i j=true)
    (hn:alphaBad e a b c q n):False := by
  classical
  let f:Fin 11 ↪ Fin 23:=⟨g ∘ (fun i=>Fin.ofNat 13 (n/16^i.val%16)),g.injective.comp hn.1⟩
  let W:Finset (Fin 23):=univ.image f
  have hW:W.card=11:=by simp [W,card_image_of_injective _ f.injective]
  have hI:C.IsIndepSet (W : Set (Fin 23)):=by
    change C.IsIndepSet ((univ.image f : Finset (Fin 23)) : Set (Fin 23))
    apply image_independent C f
    intro i j had
    let vi:Fin 13:=Fin.ofNat 13 (n/16^i.val%16)
    let vj:Fin 13:=Fin.ofNat 13 (n/16^j.val%16)
    change C.Adj (g vi) (g vj) at had
    exact Bool.noConfusion ((hn.2 i j).symm.trans (he vi vj had))
  have hh:=ha W hI
  omega

end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_0: ([] : List Row).all (fun r=>decide (rowCheck 0 0 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_0 (b c:Fin 11) (q:Fin 6):
    eligible 0 0 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_1: ([] : List Row).all (fun r=>decide (rowCheck 0 1 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_1 (b c:Fin 11) (q:Fin 6):
    eligible 0 1 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_2_p0: rows0_2_p0.all (fun r=>decide (rowCheck 0 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_2_p10: rows0_2_p10.all (fun r=>decide (rowCheck 0 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_2_p20: rows0_2_p20.all (fun r=>decide (rowCheck 0 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_2: (rows0_2 : List Row).all (fun r=>decide (rowCheck 0 2 r))=true := by
  simp only [rows0_2,List.all_append,v0_2_p0,v0_2_p10,v0_2_p20,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_2 (b c:Fin 11) (q:Fin 6):
    eligible 0 2 b c q → (b,c,q)∈keys (rows0_2 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_3_p0: rows0_3_p0.all (fun r=>decide (rowCheck 0 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_3_p10: rows0_3_p10.all (fun r=>decide (rowCheck 0 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_3: (rows0_3 : List Row).all (fun r=>decide (rowCheck 0 3 r))=true := by
  simp only [rows0_3,List.all_append,v0_3_p0,v0_3_p10,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_3 (b c:Fin 11) (q:Fin 6):
    eligible 0 3 b c q → (b,c,q)∈keys (rows0_3 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_4_p0: rows0_4_p0.all (fun r=>decide (rowCheck 0 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_4: (rows0_4 : List Row).all (fun r=>decide (rowCheck 0 4 r))=true := by
  simp only [rows0_4,List.all_append,v0_4_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_4 (b c:Fin 11) (q:Fin 6):
    eligible 0 4 b c q → (b,c,q)∈keys (rows0_4 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_5_p0: rows0_5_p0.all (fun r=>decide (rowCheck 0 5 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_5: (rows0_5 : List Row).all (fun r=>decide (rowCheck 0 5 r))=true := by
  simp only [rows0_5,List.all_append,v0_5_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_5 (b c:Fin 11) (q:Fin 6):
    eligible 0 5 b c q → (b,c,q)∈keys (rows0_5 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v0_6_p0: rows0_6_p0.all (fun r=>decide (rowCheck 0 6 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_6: (rows0_6 : List Row).all (fun r=>decide (rowCheck 0 6 r))=true := by
  simp only [rows0_6,List.all_append,v0_6_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_6 (b c:Fin 11) (q:Fin 6):
    eligible 0 6 b c q → (b,c,q)∈keys (rows0_6 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_7: ([] : List Row).all (fun r=>decide (rowCheck 0 7 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_7 (b c:Fin 11) (q:Fin 6):
    eligible 0 7 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_8: ([] : List Row).all (fun r=>decide (rowCheck 0 8 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_8 (b c:Fin 11) (q:Fin 6):
    eligible 0 8 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_9: ([] : List Row).all (fun r=>decide (rowCheck 0 9 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_9 (b c:Fin 11) (q:Fin 6):
    eligible 0 9 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid0_10: ([] : List Row).all (fun r=>decide (rowCheck 0 10 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete0_10 (b c:Fin 11) (q:Fin 6):
    eligible 0 10 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_0: ([] : List Row).all (fun r=>decide (rowCheck 1 0 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_0 (b c:Fin 11) (q:Fin 6):
    eligible 1 0 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_1_p0: rows1_1_p0.all (fun r=>decide (rowCheck 1 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_1_p10: rows1_1_p10.all (fun r=>decide (rowCheck 1 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_1_p20: rows1_1_p20.all (fun r=>decide (rowCheck 1 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_1_p30: rows1_1_p30.all (fun r=>decide (rowCheck 1 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_1_p40: rows1_1_p40.all (fun r=>decide (rowCheck 1 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_1: (rows1_1 : List Row).all (fun r=>decide (rowCheck 1 1 r))=true := by
  simp only [rows1_1,List.all_append,v1_1_p0,v1_1_p10,v1_1_p20,v1_1_p30,v1_1_p40,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_1 (b c:Fin 11) (q:Fin 6):
    eligible 1 1 b c q → (b,c,q)∈keys (rows1_1 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_2_p0: rows1_2_p0.all (fun r=>decide (rowCheck 1 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_2_p10: rows1_2_p10.all (fun r=>decide (rowCheck 1 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_2_p20: rows1_2_p20.all (fun r=>decide (rowCheck 1 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_2_p30: rows1_2_p30.all (fun r=>decide (rowCheck 1 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_2: (rows1_2 : List Row).all (fun r=>decide (rowCheck 1 2 r))=true := by
  simp only [rows1_2,List.all_append,v1_2_p0,v1_2_p10,v1_2_p20,v1_2_p30,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_2 (b c:Fin 11) (q:Fin 6):
    eligible 1 2 b c q → (b,c,q)∈keys (rows1_2 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_3_p0: rows1_3_p0.all (fun r=>decide (rowCheck 1 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_3_p10: rows1_3_p10.all (fun r=>decide (rowCheck 1 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_3_p20: rows1_3_p20.all (fun r=>decide (rowCheck 1 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_3: (rows1_3 : List Row).all (fun r=>decide (rowCheck 1 3 r))=true := by
  simp only [rows1_3,List.all_append,v1_3_p0,v1_3_p10,v1_3_p20,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_3 (b c:Fin 11) (q:Fin 6):
    eligible 1 3 b c q → (b,c,q)∈keys (rows1_3 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_4_p0: rows1_4_p0.all (fun r=>decide (rowCheck 1 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_4_p10: rows1_4_p10.all (fun r=>decide (rowCheck 1 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_4: (rows1_4 : List Row).all (fun r=>decide (rowCheck 1 4 r))=true := by
  simp only [rows1_4,List.all_append,v1_4_p0,v1_4_p10,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_4 (b c:Fin 11) (q:Fin 6):
    eligible 1 4 b c q → (b,c,q)∈keys (rows1_4 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_5_p0: rows1_5_p0.all (fun r=>decide (rowCheck 1 5 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_5: (rows1_5 : List Row).all (fun r=>decide (rowCheck 1 5 r))=true := by
  simp only [rows1_5,List.all_append,v1_5_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_5 (b c:Fin 11) (q:Fin 6):
    eligible 1 5 b c q → (b,c,q)∈keys (rows1_5 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_6_p0: rows1_6_p0.all (fun r=>decide (rowCheck 1 6 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_6: (rows1_6 : List Row).all (fun r=>decide (rowCheck 1 6 r))=true := by
  simp only [rows1_6,List.all_append,v1_6_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_6 (b c:Fin 11) (q:Fin 6):
    eligible 1 6 b c q → (b,c,q)∈keys (rows1_6 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v1_7_p0: rows1_7_p0.all (fun r=>decide (rowCheck 1 7 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_7: (rows1_7 : List Row).all (fun r=>decide (rowCheck 1 7 r))=true := by
  simp only [rows1_7,List.all_append,v1_7_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_7 (b c:Fin 11) (q:Fin 6):
    eligible 1 7 b c q → (b,c,q)∈keys (rows1_7 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_8: ([] : List Row).all (fun r=>decide (rowCheck 1 8 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_8 (b c:Fin 11) (q:Fin 6):
    eligible 1 8 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_9: ([] : List Row).all (fun r=>decide (rowCheck 1 9 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_9 (b c:Fin 11) (q:Fin 6):
    eligible 1 9 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid1_10: ([] : List Row).all (fun r=>decide (rowCheck 1 10 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete1_10 (b c:Fin 11) (q:Fin 6):
    eligible 1 10 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_0: ([] : List Row).all (fun r=>decide (rowCheck 2 0 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_0 (b c:Fin 11) (q:Fin 6):
    eligible 2 0 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p0: rows2_1_p0.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p10: rows2_1_p10.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p20: rows2_1_p20.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p30: rows2_1_p30.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p40: rows2_1_p40.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p50: rows2_1_p50.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p60: rows2_1_p60.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p70: rows2_1_p70.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p80: rows2_1_p80.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_1_p90: rows2_1_p90.all (fun r=>decide (rowCheck 2 1 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_1: (rows2_1 : List Row).all (fun r=>decide (rowCheck 2 1 r))=true := by
  simp only [rows2_1,List.all_append,v2_1_p0,v2_1_p10,v2_1_p20,v2_1_p30,v2_1_p40,v2_1_p50,v2_1_p60,v2_1_p70,v2_1_p80,v2_1_p90,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_1 (b c:Fin 11) (q:Fin 6):
    eligible 2 1 b c q → (b,c,q)∈keys (rows2_1 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p0: rows2_2_p0.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p10: rows2_2_p10.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p20: rows2_2_p20.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p30: rows2_2_p30.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p40: rows2_2_p40.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p50: rows2_2_p50.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_2_p60: rows2_2_p60.all (fun r=>decide (rowCheck 2 2 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_2: (rows2_2 : List Row).all (fun r=>decide (rowCheck 2 2 r))=true := by
  simp only [rows2_2,List.all_append,v2_2_p0,v2_2_p10,v2_2_p20,v2_2_p30,v2_2_p40,v2_2_p50,v2_2_p60,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_2 (b c:Fin 11) (q:Fin 6):
    eligible 2 2 b c q → (b,c,q)∈keys (rows2_2 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_3_p0: rows2_3_p0.all (fun r=>decide (rowCheck 2 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_3_p10: rows2_3_p10.all (fun r=>decide (rowCheck 2 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_3_p20: rows2_3_p20.all (fun r=>decide (rowCheck 2 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_3_p30: rows2_3_p30.all (fun r=>decide (rowCheck 2 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_3_p40: rows2_3_p40.all (fun r=>decide (rowCheck 2 3 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_3: (rows2_3 : List Row).all (fun r=>decide (rowCheck 2 3 r))=true := by
  simp only [rows2_3,List.all_append,v2_3_p0,v2_3_p10,v2_3_p20,v2_3_p30,v2_3_p40,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_3 (b c:Fin 11) (q:Fin 6):
    eligible 2 3 b c q → (b,c,q)∈keys (rows2_3 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_4_p0: rows2_4_p0.all (fun r=>decide (rowCheck 2 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_4_p10: rows2_4_p10.all (fun r=>decide (rowCheck 2 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_4_p20: rows2_4_p20.all (fun r=>decide (rowCheck 2 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_4_p30: rows2_4_p30.all (fun r=>decide (rowCheck 2 4 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_4: (rows2_4 : List Row).all (fun r=>decide (rowCheck 2 4 r))=true := by
  simp only [rows2_4,List.all_append,v2_4_p0,v2_4_p10,v2_4_p20,v2_4_p30,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_4 (b c:Fin 11) (q:Fin 6):
    eligible 2 4 b c q → (b,c,q)∈keys (rows2_4 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_5_p0: rows2_5_p0.all (fun r=>decide (rowCheck 2 5 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_5_p10: rows2_5_p10.all (fun r=>decide (rowCheck 2 5 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_5_p20: rows2_5_p20.all (fun r=>decide (rowCheck 2 5 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_5: (rows2_5 : List Row).all (fun r=>decide (rowCheck 2 5 r))=true := by
  simp only [rows2_5,List.all_append,v2_5_p0,v2_5_p10,v2_5_p20,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_5 (b c:Fin 11) (q:Fin 6):
    eligible 2 5 b c q → (b,c,q)∈keys (rows2_5 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_6_p0: rows2_6_p0.all (fun r=>decide (rowCheck 2 6 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_6_p10: rows2_6_p10.all (fun r=>decide (rowCheck 2 6 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_6: (rows2_6 : List Row).all (fun r=>decide (rowCheck 2 6 r))=true := by
  simp only [rows2_6,List.all_append,v2_6_p0,v2_6_p10,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_6 (b c:Fin 11) (q:Fin 6):
    eligible 2 6 b c q → (b,c,q)∈keys (rows2_6 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_7_p0: rows2_7_p0.all (fun r=>decide (rowCheck 2 7 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_7: (rows2_7 : List Row).all (fun r=>decide (rowCheck 2 7 r))=true := by
  simp only [rows2_7,List.all_append,v2_7_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_7 (b c:Fin 11) (q:Fin 6):
    eligible 2 7 b c q → (b,c,q)∈keys (rows2_7 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_8_p0: rows2_8_p0.all (fun r=>decide (rowCheck 2 8 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_8: (rows2_8 : List Row).all (fun r=>decide (rowCheck 2 8 r))=true := by
  simp only [rows2_8,List.all_append,v2_8_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_8 (b c:Fin 11) (q:Fin 6):
    eligible 2 8 b c q → (b,c,q)∈keys (rows2_8 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem v2_9_p0: rows2_9_p0.all (fun r=>decide (rowCheck 2 9 r))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_9: (rows2_9 : List Row).all (fun r=>decide (rowCheck 2 9 r))=true := by
  simp only [rows2_9,List.all_append,v2_9_p0,Bool.true_and]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_9 (b c:Fin 11) (q:Fin 6):
    eligible 2 9 b c q → (b,c,q)∈keys (rows2_9 : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid2_10: ([] : List Row).all (fun r=>decide (rowCheck 2 10 r))=true := by
  rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete2_10 (b c:Fin 11) (q:Fin 6):
    eligible 2 10 b c q → (b,c,q)∈keys ([] : List Row) := by
  fin_cases b <;> revert c q <;> decide
end H4B3
namespace H4B3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem valid_all (e:Fin 3) (a:Fin 11):(table e a).all (fun r=>decide (rowCheck e a r))=true := by
  fin_cases e <;> fin_cases a
  · exact valid0_0
  · exact valid0_1
  · exact valid0_2
  · exact valid0_3
  · exact valid0_4
  · exact valid0_5
  · exact valid0_6
  · exact valid0_7
  · exact valid0_8
  · exact valid0_9
  · exact valid0_10
  · exact valid1_0
  · exact valid1_1
  · exact valid1_2
  · exact valid1_3
  · exact valid1_4
  · exact valid1_5
  · exact valid1_6
  · exact valid1_7
  · exact valid1_8
  · exact valid1_9
  · exact valid1_10
  · exact valid2_0
  · exact valid2_1
  · exact valid2_2
  · exact valid2_3
  · exact valid2_4
  · exact valid2_5
  · exact valid2_6
  · exact valid2_7
  · exact valid2_8
  · exact valid2_9
  · exact valid2_10
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem complete_all (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (h:eligible e a b c q):(b,c,q)∈keys (table e a) := by
  fin_cases e <;> fin_cases a
  · exact complete0_0 b c q h
  · exact complete0_1 b c q h
  · exact complete0_2 b c q h
  · exact complete0_3 b c q h
  · exact complete0_4 b c q h
  · exact complete0_5 b c q h
  · exact complete0_6 b c q h
  · exact complete0_7 b c q h
  · exact complete0_8 b c q h
  · exact complete0_9 b c q h
  · exact complete0_10 b c q h
  · exact complete1_0 b c q h
  · exact complete1_1 b c q h
  · exact complete1_2 b c q h
  · exact complete1_3 b c q h
  · exact complete1_4 b c q h
  · exact complete1_5 b c q h
  · exact complete1_6 b c q h
  · exact complete1_7 b c q h
  · exact complete1_8 b c q h
  · exact complete1_9 b c q h
  · exact complete1_10 b c q h
  · exact complete2_0 b c q h
  · exact complete2_1 b c q h
  · exact complete2_2 b c q h
  · exact complete2_3 b c q h
  · exact complete2_4 b c q h
  · exact complete2_5 b c q h
  · exact complete2_6 b c q h
  · exact complete2_7 b c q h
  · exact complete2_8 b c q h
  · exact complete2_9 b c q h
  · exact complete2_10 b c q h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem table_cover (m:Fin 4) (e:Fin 3) (a b c:Fin 11) (q:Fin 6) (h:eligible e a b c q):
    (∃ n,alphaBad e a b c q n) ∨ (∃ n,good m e a b c q n) ∨ exceptional m e a b c q := by
  have hh:=complete_all e a b c q h
  obtain ⟨r,hr,he⟩:=List.mem_map.mp hh
  have hv:=of_decide_eq_true (List.all_eq_true.mp (valid_all e a) r hr)
  have hb:r.b=b:=congrArg Prod.fst he
  have hc:r.c=c:=congrArg (fun x=>x.2.1) he
  have hq:r.q=q:=congrArg (fun x=>x.2.2) he
  unfold rowCheck at hv
  rw [hb,hc,hq] at hv
  rcases hv with ha|hm
  · exact Or.inl ⟨_,ha⟩
  · rcases hm m with hg|hx
    · exact Or.inr (Or.inl ⟨_,hg⟩)
    · exact Or.inr (Or.inr hx)
end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem partition (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
    (x : Fin 3 ↪ Fin 23)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 3 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 3 => U.filter (C.Adj (x i))
  let R := U\(L 0∪L 1∪L 2)
  have hU (w : Fin 23) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
    refine ⟨(mem_sdiff.mp hw).1,?_⟩
    intro i h
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hL (i : Fin 3) (w : Fin 23) (hw : w∈L i) :
      w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
  change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hw := hU w (hL i w hwi).1
    exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
      (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
  · intro w hw v hv hadj
    have hex : ∃ i : Fin 3, w∈L i := by
      rcases mem_union.mp hw with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨i,hi⟩:=hex
    have hh := hU w (hL i w hi).1
    exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
      (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
  · intro w hw i hadj
    have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
    apply (mem_sdiff.mp hw).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hh)
    · exact mem_union_left _ (mem_union_right _ hh)
    · exact mem_union_right _ hh
  · intro w y z hw hy hz hwy hwz
    have hh := hU w (mem_sdiff.mp hw).1
    exact no_branch C T w y z (hn w hh.1 hh.2)
      (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz

end H4B3
open Finset SimpleGraph
open scoped Classical

namespace H4B3
open H4Branch

set_option maxHeartbeats 3000000 in
theorem indexed (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (x : Fin 3 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 3) (hc : ∀ i j : Fin 3, core e i j=true ↔ C.Adj (x i) (x j)) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 3 => U.filter (C.Adj (x i))
    ∃ (a b c:Fin 11) (q:Fin 6), eligible e a b c q ∧
      ∃ g:Fin 13 ↪ Fin 23,univ.image g=T ∧
        ∀ i j,edge e a b c q i j=true↔C.Adj (g i) (g j) := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 3 => U.filter (C.Adj (x i))
  let V := L 0∪L 1∪L 2
  let R := U\V
  obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
  change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
  change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
  change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
  change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
  have hB : B.card=3 := by simp [B,card_image_of_injective _ x.injective]
  have hBT : B⊆T := by
    intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    exact (hx i).1
  have hU : U.card=10 := by rw [card_sdiff_of_subset hBT,hB,hT]
  have hLU (i : Fin 3) : L i⊆U := filter_subset _ _
  have hVU : V⊆U := union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)
  have hV : V.card=(L 0).card+(L 1).card+(L 2).card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
      card_union_of_disjoint (hdis 0 1 (by decide))]
  have hR : R.card=10-V.card := by rw [card_sdiff_of_subset hVU,hU]
  have hsum : (L 0).card+(L 1).card+(L 2).card ≤ 10 := by
    have h:=card_le_card hVU
    omega
  let a : Fin 11 := ⟨(L 0).card,by omega⟩
  let b : Fin 11 := ⟨(L 1).card,by omega⟩
  let c : Fin 11 := ⟨(L 2).card,by omega⟩
  have hdeg (i : Fin 3) :
      2 ≤ (L i).card+((univ : Finset (Fin 3)).filter (fun j=>core e i j=true)).card := by
    let D := (univ : Finset (Fin 3)).filter (fun j=>core e i j=true)
    have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
      intro u hu
      obtain ⟨huT,ha⟩:=mem_filter.mp hu
      by_cases h : u∈B
      · obtain ⟨j,_,rfl⟩:=mem_image.mp h
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
    obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
    have hpair : ({v,w}:Finset (Fin 23))⊆T.filter (C.Adj (x i)) := by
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
  have hcard : ∀ (e : Fin 3) (i : Fin 3) (n : Fin 11),
      2≤n.val+((univ : Finset (Fin 3)).filter (fun j=>core e i j=true)).card →
      need e i≤n.val := by decide
  obtain ⟨r,Q,hrn,hr,hQ,hord⟩:=exact_pair_order C R hm
  have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
  have hQ5:Q<6:=by omega
  let q:Fin 6:=⟨Q,hQ5⟩
  have hel:eligible e a b c q := by
    refine ⟨?_,hcard e 0 a (hdeg 0),hcard e 1 b (hdeg 1),hcard e 2 c (hdeg 2)⟩
    change (L 0).card+(L 1).card+(L 2).card+2*Q≤10
    omega
  have hrmem (u : Fin 23) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
  have hbmem (u : Fin 23) : u∈B ↔ ∃ i : Fin 3, x i=u := by simp [B]
  have hUB (u : Fin 23) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
  have hLR (i : Fin 3) (u : Fin 23) (hu : u∈L i) : u∉R := by
    intro h
    apply (mem_sdiff.mp h).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hu)
    · exact mem_union_left _ (mem_union_right _ hu)
    · exact mem_union_right _ hu
  let p := [x 0,x 1,x 2]
  let p0 := p++(L 0).toList
  let p1 := p0++(L 1).toList
  let p2 := p1++(L 2).toList
  let l := p2++r
  have hp : p.length=3 := rfl
  have hp0 : p0.length=3+a.val := by simp [p0,hp,a]
  have hp1 : p1.length=3+a.val+b.val := by simp [p1,hp0,b]
  have hp2 : p2.length=3+a.val+b.val+c.val := by simp [p2,hp1,c]
  have hl : l.length=13 := by
    simp only [l,List.length_append,hp2,hrl,hR,hV,a,b,c]
    omega
  have hpn:p.Nodup:=by
    simp [p,x.injective.ne (show (0:Fin 3)≠1 by decide),
      x.injective.ne (show (0:Fin 3)≠2 by decide),x.injective.ne (show (1:Fin 3)≠2 by decide)]
  have hpmem (u:Fin 23):u∈p↔u∈B:=by
    simp only [p,B,List.mem_cons,List.not_mem_nil,or_false,mem_image,mem_univ,true_and]
    constructor
    · intro h;rcases h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
  have pL (i : Fin 3) (u : Fin 23) (hu : u∈p) (v : Fin 23) (hv : v∈(L i).toList) : u≠v := by
    intro h
    exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ (hpmem u).mp hu)
  have LL (i j : Fin 3) (hne : i≠j) (u : Fin 23) (hu : u∈(L i).toList)
      (v : Fin 23) (hv : v∈(L j).toList) : u≠v := by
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
  have hln : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp2n,hrn,?_⟩
    intro u hu v hv he
    have hvr: v∈R := (hrmem v).mp hv
    subst v
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact hUB u (mem_sdiff.mp hvr).1 ((hpmem u).mp h)
        · exact hLR 0 u (mem_toList.mp h) hvr
      · exact hLR 1 u (mem_toList.mp h) hvr
    · exact hLR 2 u (mem_toList.mp h) hvr
  let g : Fin 13 ↪ Fin 23 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
  have g0 (i : Fin 13) (hi : i.val < 3) : g i=x ⟨i.val,hi⟩ := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_left (show i.val < p.length by omega)]
    interval_cases hv : i.val  <;> simp [p,hv]
  have gL0 (i : Fin 13) (h0 : 3 ≤ i.val) (h1 : i.val < 3+a.val) : g i∈L 0 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_right (show p.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL1 (i : Fin 13) (h0 : 3+a.val ≤ i.val) (h1 : i.val < 3+a.val+b.val) : g i∈L 1 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_right (show p0.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL2 (i : Fin 13) (h0 : 3+a.val+b.val ≤ i.val) (h1 : i.val < 3+a.val+b.val+c.val) : g i∈L 2 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_right (show p1.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have hsuml : l.length=p2.length+r.length := List.length_append
  have hrl' : r.length=13-(3+a.val+b.val+c.val) := by omega
  have gR (i : Fin 13) (h0 : 3+a.val+b.val+c.val ≤ i.val) :
      g i=r[i.val-(3+a.val+b.val+c.val)]'(by omega) := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_right (show p2.length ≤ i.val by omega)]
    congr 1
    omega
  have gRm (i : Fin 13) (h0 : 3+a.val+b.val+c.val ≤ i.val) : g i∈R := by
    rw [gR i h0]
    exact (hrmem _).mp (List.getElem_mem _)
  have gU (i : Fin 13) (hi : 3 ≤ i.val) : g i∈U := by
    by_cases h0 : i.val < 3+a.val
    · exact hLU _ (gL0 i hi h0)
    by_cases h1 : i.val < 3+a.val+b.val
    · exact hLU _ (gL1 i (by omega) h1)
    by_cases h2 : i.val < 3+a.val+b.val+c.val
    · exact hLU _ (gL2 i (by omega) h2)
    exact (mem_sdiff.mp (gRm i (by omega))).1
  have hgT:univ.image g=T:=by
    ext u
    have hp':u∈p↔u∈B:=hpmem u
    have h1:u∈l↔u∈B∨u∈L 0∨u∈L 1∨u∈L 2∨u∈R:=by
      simp only [l,p2,p1,p0,List.mem_append,mem_toList,hrmem,hp']
      tauto
    constructor
    · intro hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      by_cases hi:i.val<3
      · rw [g0 i hi];exact (hx _).1
      · exact (mem_sdiff.mp (gU i (by omega))).1
    · intro hu
      have hh:u∈l:=by
        apply h1.mpr
        by_cases h:u∈B
        · exact Or.inl h
        have huU:u∈U:=mem_sdiff.mpr ⟨hu,h⟩
        by_cases h:u∈V
        · simp only [V,mem_union] at h
          tauto
        · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨huU,h⟩))))
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hh
      exact mem_image.mpr ⟨⟨i.val,by simpa only [hl] using i.isLt⟩,mem_univ _,hi⟩
  refine ⟨a,b,c,q,hel,g,hgT,?_⟩
  have symm (i j:Fin 13):edge e a b c q i j=edge e a b c q j i:=by
    by_cases h:i=j
    · subst j;rfl
    · simp only [edge,if_neg h,if_neg (Ne.symm h)];rw [min_comm j i,max_comm j i]
  suffices hh:∀ i j:Fin 13,i<j→(edge e a b c q i j=true↔C.Adj (g i) (g j)) by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · exact hh i j h
    · simp [edge]
    · rw [symm,adj_comm];exact hh j i h
  intro i j hij
  have hv:i.val<j.val:=hij
  simp only [edge,if_neg (ne_of_lt hij),min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
  by_cases hj:j.val<3
  · have hi:i.val<3:=by omega
    rw [if_pos hj,g0 i hi,g0 j hj]
    have hfi:Fin.ofNat 3 i.val=(⟨i.val,hi⟩:Fin 3):=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
    have hfj:Fin.ofNat 3 j.val=(⟨j.val,hj⟩:Fin 3):=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
    rw [hfi,hfj];exact hc _ _
  rw [if_neg hj]
  have f0 (k u:Fin 3) (h:g j∈L k) (hu:g j∈L u):k=u:=by
    by_contra hn
    exact Finset.disjoint_left.mp (hdis k u hn) h hu
  by_cases hi:i.val<3
  · rw [g0 i hi]
    have hUj:=gU j (by omega)
    by_cases h0:j.val<3+a.val
    · have hm0:=gL0 j (by omega) h0
      have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=0:=by
        constructor
        · intro had;exact congrArg Fin.val (f0 _ 0 (mem_filter.mpr ⟨hUj,had⟩) hm0)
        · intro h;have h':(⟨i.val,hi⟩:Fin 3)=0:=Fin.ext h
          rw [h'];exact (mem_filter.mp hm0).2
      rw [he];interval_cases hv0:i.val <;> simp [hv0,h0] <;> omega
    by_cases h1:j.val<3+a.val+b.val
    · have hm1:=gL1 j (by omega) h1
      have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=1:=by
        constructor
        · intro had;exact congrArg Fin.val (f0 _ 1 (mem_filter.mpr ⟨hUj,had⟩) hm1)
        · intro h;have h':(⟨i.val,hi⟩:Fin 3)=1:=Fin.ext h
          rw [h'];exact (mem_filter.mp hm1).2
      rw [he];interval_cases hv0:i.val <;> simp [hv0,h0,h1] <;> omega
    by_cases h2:j.val<3+a.val+b.val+c.val
    · have hm2:=gL2 j (by omega) h2
      have he:C.Adj (x ⟨i.val,hi⟩) (g j)↔i.val=2:=by
        constructor
        · intro had;exact congrArg Fin.val (f0 _ 2 (mem_filter.mpr ⟨hUj,had⟩) hm2)
        · intro h;have h':(⟨i.val,hi⟩:Fin 3)=2:=Fin.ext h
          rw [h'];exact (mem_filter.mp hm2).2
      rw [he];interval_cases hv0:i.val <;> simp [hv0,h0,h1,h2] <;> omega
    · have hh:=hres _ (gRm j (by omega)) (⟨i.val,hi⟩:Fin 3)
      rw [iff_false_intro hh]
      interval_cases hv0 : i.val <;> simp [hv0,h0,h1,h2] <;> omega
  have hi3 : 3 ≤ i.val := by omega
  have hj3 : 3 ≤ j.val := by omega
  have hi0:i.val≠0:=by omega
  have hi1:i.val≠1:=by omega
  have hi2:i.val≠2:=by omega
  simp only [if_neg hi0,if_neg hi1,if_neg hi2,decide_eq_true_eq]
  by_cases hRi : 3+a.val+b.val+c.val ≤ i.val
  · have hRj : 3+a.val+b.val+c.val ≤ j.val := by omega
    rw [gR i hRi,gR j hRj,hord]
    change _ ↔ _ ∧ _ < 2*Q ∧ _ < 2*Q ∧ _
    have hq : q.val = Q := rfl
    simp only [hq]
    omega
  · have hno:¬C.Adj (g i) (g j):=by
      by_cases u:i.val<3+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 u))) _ (gU j hj3)
      by_cases v:i.val<3+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) v))) _ (gU j hj3)
      · exact hleaf _ (mem_union_right _ (gL2 i (by omega) (by omega))) _ (gU j hj3)
    simp [hRi,hno]

end H4B3
open Finset SimpleGraph
open scoped Classical
namespace H4B3
open H4Branch
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem three_actual (m:Fin 4) (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
    (ha:∀ S:Finset (Fin 23),C.IsIndepSet (S : Set (Fin 23))→S.card≤10)
    (S:Finset (Fin 23)) (hS:S.card=10) (hI:C.IsIndepSet (S : Set (Fin 23)))
    (hB:(((univ : Finset (Fin 23))\S).filter (branch C ((univ : Finset (Fin 23))\S))).card=3)
    (hMin:∀ W:Finset (Fin 23),W.card=10→C.IsIndepSet (W : Set (Fin 23))→
      3≤(((univ : Finset (Fin 23))\W).filter (branch C ((univ : Finset (Fin 23))\W))).card):
    H4Attachment.target m ⊑ Cᶜ := by
  classical
  let T:=(univ : Finset (Fin 23))\S
  have hT:T.card=13:=by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  obtain ⟨x,e,hx,hn,hc⟩:=choose_three C T ht hB
  obtain ⟨a,b,c,q,hel,g,hg,he⟩:=indexed C T hT x hx hn e hc
  rcases table_cover m e a b c q hel with ⟨n,hn⟩|⟨n,hn⟩|hh
  · exact (no_alphaBad C ha g e a b c q n (fun i j=>(he i j).mpr) hn).elim
  · exact lift_good m e a b c q n hn C g (fun i j=>(he i j).mpr)
  · rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · obtain ⟨w,hw⟩:=card_pos.mp (by omega:S.card>0)
      have hmem (i:Fin 13):g i∈T:=hg ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      exact rescue2 C ht g he w (fun i h=>(mem_sdiff.mp (hmem i)).2 (h.symm ▸ hw))
    · exact rescue0_all C ht S hI g hg he hMin
end H4B3
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H1
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.H1 := by
  classical
  intro m C ht ha hgate hmin h3
  obtain ⟨S,hS,hI,hB⟩:=h3
  let T:=(univ : Finset (Fin 23))\S
  have hEq (U:Finset (Fin 23)):U.filter (H4Branch.branch C U)=U.filter (fun a=>2≤(U.filter (C.Adj a)).card):=by
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C U]
    ext v
    simp [H4Branch.branch]
  have hB':(T.filter (H4Branch.branch C T)).card=3:=by
    rw [hEq]
    exact hB
  apply H4B3.three_actual m C ht ha S hS hI hB'
  intro W hW hWi
  let U:=(univ : Finset (Fin 23))\W
  have h:=hmin W hW hWi
  change 3≤(U.filter (H4Branch.branch C U)).card
  rw [hEq]
  exact h
