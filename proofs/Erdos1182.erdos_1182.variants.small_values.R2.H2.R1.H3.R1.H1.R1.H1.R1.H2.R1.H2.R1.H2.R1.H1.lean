import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! For seven exterior branching vertices, short cycles are discharged
by the parent results. The remaining 37 forest cores and seven-cycle
have every eligible exterior leaf allocation covered by explicit
kernel-checked 11-vertex maps. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
namespace TwoAttachment
def target : SimpleGraph (Fin 11) :=
  { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
    symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
    loopless := ⟨by simp⟩ }

def gate (x y d : Nat) (e : Bool) : Prop :=
  (x≤3 ∧ y≤3) ∨ (e=false ∧
    ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
     (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
     (x=4 ∧ y=4 ∧ d=4)))
instance (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance

noncomputable def graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
  gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
    (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))

end TwoAttachment
namespace ExteriorMatchingSimple
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pair_order : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
        C.Adj l[i] l[j] → i/2=j/2 := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_pair_order
end ExteriorMatchingSimple
namespace NineStarMatching
def branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
    ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
 (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_no_branch
def allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
  ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
    ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b
end NineStarMatching
namespace FourBranchStructure
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch_square : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
    (hxz : x≠z) (hyw : y≠w)
    (hbx : branch C ((univ : Finset (Fin 21))\S) x)
    (hby : branch C ((univ : Finset (Fin 21))\S) y)
    (hbz : branch C ((univ : Finset (Fin 21))\S) z)
    (hbw : branch C ((univ : Finset (Fin 21))\S) w)
    (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_no_branch_square
end FourBranchStructure
namespace FiveCore
open NineStarMatching
def cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val

def mask (i j : Fin 11) : Bool :=
  (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch_cycle5 : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x : Fin 5 ↪ Fin 21)
    (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
    (hc : ∀ i j, cyc i j=true → C.Adj (x i) (x j)), False := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_f5_no_branch_cycle5
end FiveCore
namespace SixCycle
open NineStarMatching
def cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
def side (i : Fin 6) : Bool := i.val%2==0
def opp (i : Fin 6) : Fin 6 := i+3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem lift_mask : ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
    (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
    (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→FiveCore.mask i j=true)
    (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), TwoAttachment.target ⊑ Cᶜ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_c6_lift_mask
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cycle_embeds : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
    (hc : ∀ i j,cyc i j=true→C.Adj (x i) (x j)), TwoAttachment.target ⊑ Cᶜ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.cycle_gate
end SixCycle
namespace SixForest
open NineStarMatching
def pairBit (i j : Fin 6) : Fin 15 :=
  let a := (min i j).val
  let b := (max i j).val
  Fin.ofNat 15 (a*(11-a)/2+b-a-1)
def code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
def core (e : Fin 20) (i j : Fin 6) : Bool :=
  if i=j then false else (code e).testBit (pairBit i j).val
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem six_selected (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x : Fin 6 ↪ Fin 21)
    (hx : ∀ i,x i∈(univ : Finset (Fin 21))\S ∧ branch C ((univ : Finset (Fin 21))\S) (x i)) :
    TwoAttachment.target ⊑ Cᶜ ∨
    ∃ p : Fin 6 ↪ Fin 6,∃ e : Fin 20,
      ∀ i j,core e i j=true↔C.Adj (x (p i)) (x (p j)) := by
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
  let branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let f5_cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val
  let f5_pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let f5_code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
  let f5_core (e : Fin 10) (i j : Fin 5) : Bool :=
    if i=j then false else (f5_code e).testBit (f5_pairBit i j).val
  let f5_rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
    if i=j then false else r.val.testBit (f5_pairBit i j).val
  let f5_perm (t : Nat) (i : Fin 5) : Fin 5 :=
    Fin.ofNat 5 (t / 16 / 8^i.val % 8)
  let f5_kind (t : Nat) : Nat := t % 16
  let f5_rawGood (r : Fin 1024) (t : Nat) : Prop :=
    Function.Injective (f5_perm t) ∧
    (if f5_kind t<10 then
      ∀ i j : Fin 5, f5_rawCore r (f5_perm t i) (f5_perm t j)=f5_core (Fin.ofNat 10 (f5_kind t)) i j
    else if f5_kind t=10 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 0) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true
    else if f5_kind t=11 then
      f5_rawCore r (f5_perm t 0) (f5_perm t 1)=true ∧ f5_rawCore r (f5_perm t 1) (f5_perm t 2)=true ∧
      f5_rawCore r (f5_perm t 2) (f5_perm t 3)=true ∧ f5_rawCore r (f5_perm t 3) (f5_perm t 0)=true
    else ∀ i j : Fin 5, f5_cyc i j=true → f5_rawCore r (f5_perm t i) (f5_perm t j)=true)
  letI inst_20 (r : Fin 1024) (t : Nat) : Decidable (f5_rawGood r t) := by unfold f5_rawGood; infer_instance
  let c6_cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
  let f6_pairBit (i j : Fin 6) : Fin 15 :=
    let a := (min i j).val
    let b := (max i j).val
    Fin.ofNat 15 (a*(11-a)/2+b-a-1)
  let f6_code (e : Fin 20) : Nat := ![0,1,3,7,15,31,36,37,44,45,60,61,106,120,121,122,656,657,659,692] e
  let f6_core (e : Fin 20) (i j : Fin 6) : Bool :=
    if i=j then false else (f6_code e).testBit (f6_pairBit i j).val
  let f6_rawCore (e : Fin 10) (m : Fin 32) (i j : Fin 6) : Bool :=
    let a := (min i j).val
    let b := (max i j).val
    if i=j then false
    else if b=5 then m.val.testBit a
    else f5_core e (Fin.ofNat 5 a) (Fin.ofNat 5 b)
  let f6_perm (t : Nat) (i : Fin 6) : Fin 6 :=
    Fin.ofNat 6 (t / 32 / 8^i.val % 8)
  let f6_kind (t : Nat) : Nat := t % 32
  let f6_rawGood (e : Fin 10) (m : Fin 32) (t : Nat) : Prop :=
    Function.Injective (f6_perm t) ∧
    (if f6_kind t<20 then
      ∀ i j : Fin 6, f6_rawCore e m (f6_perm t i) (f6_perm t j)=f6_core (Fin.ofNat 20 (f6_kind t)) i j
    else if f6_kind t=20 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 0) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true
    else if f6_kind t=21 then
      f6_rawCore e m (f6_perm t 0) (f6_perm t 1)=true ∧ f6_rawCore e m (f6_perm t 1) (f6_perm t 2)=true ∧
      f6_rawCore e m (f6_perm t 2) (f6_perm t 3)=true ∧ f6_rawCore e m (f6_perm t 3) (f6_perm t 0)=true
    else if f6_kind t=22 then
      ∀ i j : Fin 5, f5_cyc i j=true →
        f6_rawCore e m (f6_perm t (Fin.castAdd 1 i)) (f6_perm t (Fin.castAdd 1 j))=true
    else ∀ i j : Fin 6, c6_cyc i j=true → f6_rawCore e m (f6_perm t i) (f6_perm t j)=true)
  letI inst_23 (e : Fin 10) (m : Fin 32) (t : Nat) : Decidable (f6_rawGood e m t) := by unfold f6_rawGood; infer_instance
  let f6_extend5 (p : Fin 5→Fin 5) (hp : Function.Injective p) : Fin 6 ↪ Fin 6 := by
    let f : Fin 6→Fin 6 := Fin.addCases (m:=5) (n:=1) (motive:=fun _=>Fin 6) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 5 j)
    have hL (i : Fin 5) : f (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := Fin.addCases_left _
    have hR (i : Fin 1) : f (Fin.natAdd 5 i)=Fin.natAdd 5 i := Fin.addCases_right _
    refine ⟨f,?_⟩
    intro i j
    refine Fin.addCases (m:=5) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 a)=f j→Fin.castAdd 1 a=j) ?_ ?_ j
      · intro b h;rw [hL,hL] at h
        exact congrArg (Fin.castAdd 1) (hp (Fin.castAdd_injective 5 1 h))
      · intro b h;rw [hL,hR] at h
        have hh:=congrArg Fin.val h
        change (p a).val=5+b.val at hh
        omega
    · intro a
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd 5 a)=f j→Fin.natAdd 5 a=j) ?_ ?_ j
      · intro b h;rw [hR,hL] at h
        have hh:=congrArg Fin.val h
        change 5+a.val=(p b).val at hh
        omega
      · intro b h;rw [hR,hR] at h;exact h
  have no_branch_square : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
      (hxz : x≠z) (hyw : y≠w)
      (hbx : branch C ((univ : Finset (Fin 21))\S) x)
      (hby : branch C ((univ : Finset (Fin 21))\S) y)
      (hbz : branch C ((univ : Finset (Fin 21))\S) z)
      (hbw : branch C ((univ : Finset (Fin 21))\S) w)
      (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := packed_no_branch_square
  have f5_no_branch_cycle5 : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
      (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
      (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
      (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬graphGate C S a b)
      (x : Fin 5 ↪ Fin 21)
      (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
      (hc : ∀ i j, f5_cyc i j=true → C.Adj (x i) (x j)), False := packed_f5_no_branch_cycle5
  have f5_checked_code : ∀ (r : Fin 1024), ∃ t : Nat, f5_rawGood r t := packed_f5_checked_code
  have f5_raw_exists : ∀ (C : SimpleGraph (Fin 21)) (x : Fin 5 ↪ Fin 21), ∃ r : Fin 1024, ∀ i j : Fin 5, f5_rawCore r i j=true ↔ C.Adj (x i) (x j) := packed_f5_raw_exists
  have f6_checked_code : ∀ (e : Fin 10) (m : Fin 32), ∃ t : Nat, f6_rawGood e m t := packed_f6_checked_code
  have f6_raw_exists : ∀ (C : SimpleGraph (Fin 21)) (x : Fin 6 ↪ Fin 21) (e : Fin 10)
      (h : ∀ i j : Fin 5,f5_core e i j=true↔C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j))), ∃ m : Fin 32,∀ i j : Fin 6,f6_rawCore e m i j=true↔C.Adj (x i) (x j) := packed_f6_raw_exists
  have f6_extend5_left : ∀ (p : Fin 5→Fin 5) (hp : Function.Injective p) (i : Fin 5), f6_extend5 p hp (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := packed_f6_extend5_left
  classical
  let T := (univ : Finset (Fin 21))\S
  let x5 : Fin 5 ↪ Fin 21 := ⟨fun i=>x (Fin.castAdd 1 i),x.injective.comp (Fin.castAdd_injective 5 1)⟩
  obtain ⟨r,hr⟩:=f5_raw_exists C x5
  obtain ⟨t,hgood⟩:=f5_checked_code r
  unfold f5_rawGood at hgood
  obtain ⟨hp,hcert⟩:=hgood
  let y5 : Fin 5 ↪ Fin 21 := ⟨x5 ∘ f5_perm t,x5.injective.comp hp⟩
  have hy5 (i : Fin 5) : y5 i∈T ∧ branch C T (y5 i) := hx _
  have hyn (i : Fin 5) : y5 i∉S := (mem_sdiff.mp (hy5 i).1).2
  split at hcert
  · let p := f6_extend5 (f5_perm t) hp
    let y := p.trans x
    have hy (i : Fin 6) : y i∈T ∧ branch C T (y i) := hx _
    have hys : ∀ i : Fin 6,y i∉S := fun i=>(mem_sdiff.mp (hy i).1).2
    let e : Fin 10 := Fin.ofNat 10 (f5_kind t)
    have hraw (i j : Fin 5) : f5_core e i j=true↔C.Adj (y (Fin.castAdd 1 i)) (y (Fin.castAdd 1 j)) := by
      change f5_core _ i j=true↔C.Adj (x (p _)) (x (p _))
      rw [f6_extend5_left (f5_perm t) hp i,f6_extend5_left (f5_perm t) hp j,←hcert i j]
      exact hr _ _
    obtain ⟨m,hm⟩:=f6_raw_exists C y e hraw
    obtain ⟨t6,hgood6⟩:=f6_checked_code e m
    unfold f6_rawGood at hgood6
    obtain ⟨hp6,hcert6⟩:=hgood6
    let w : Fin 6 ↪ Fin 21 := ⟨y ∘ f6_perm t6,y.injective.comp hp6⟩
    have hw (i : Fin 6) : w i∈T ∧ branch C T (w i) := hy _
    have hwn (i : Fin 6) : w i∉S := (mem_sdiff.mp (hw i).1).2
    split at hcert6
    · right
      let pp : Fin 6 ↪ Fin 6 := ⟨p ∘ f6_perm t6,p.injective.comp hp6⟩
      refine ⟨pp,Fin.ofNat 20 (f6_kind t6),?_⟩
      intro i j
      change f6_core (Fin.ofNat 20 (f6_kind t6)) i j=true ↔ C.Adj (y (f6_perm t6 i)) (y (f6_perm t6 j))
      rw [←hcert6 i j]
      exact hm _ _
    · split at hcert6
      · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (w 0))
          ((hm _ _).mp hcert6.1) ((hm _ _).mp hcert6.2.1)
          (w.injective.ne (by decide)) ((hm _ _).mp hcert6.2.2)).elim
      · split at hcert6
        · exact (no_branch_square C ht hα S hS hI hg (w 0) (w 1) (w 2) (w 3)
            (hwn 0) (hwn 1) (hwn 2) (hwn 3) (w.injective.ne (by decide)) (w.injective.ne (by decide))
            (hw 0).2 (hw 1).2 (hw 2).2 (hw 3).2 ((hm _ _).mp hcert6.1) ((hm _ _).mp hcert6.2.1)
            ((hm _ _).mp hcert6.2.2.1) ((hm _ _).mp hcert6.2.2.2)).elim
        · split at hcert6
          · let v : Fin 5 ↪ Fin 21 := ⟨fun i=>w (Fin.castAdd 1 i),w.injective.comp (Fin.castAdd_injective 5 1)⟩
            exact (f5_no_branch_cycle5 C ht hα S hS hI hg v (fun i=>⟨hwn _,(hw _).2⟩)
              (fun i j h=>(hm _ _).mp (hcert6 i j h))).elim
          · exact Or.inl (cycle_gate C ht hα S hS hI hg w
              (fun i=>⟨hwn i,(hw i).2⟩) (fun i j h=>(hm _ _).mp (hcert6 i j h)))
  · split at hcert
    · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (y5 0))
        ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
        (y5.injective.ne (by decide)) ((hr _ _).mp hcert.2.2)).elim
    · split at hcert
      · exact (no_branch_square C ht hα S hS hI hg (y5 0) (y5 1) (y5 2) (y5 3)
          (hyn 0) (hyn 1) (hyn 2) (hyn 3) (y5.injective.ne (by decide)) (y5.injective.ne (by decide))
          (hy5 0).2 (hy5 1).2 (hy5 2).2 (hy5 3).2 ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
          ((hr _ _).mp hcert.2.2.1) ((hr _ _).mp hcert.2.2.2)).elim
      · exact (f5_no_branch_cycle5 C ht hα S hS hI hg y5 (fun i=>⟨hyn i,(hy5 i).2⟩)
          (fun i j h=>(hr _ _).mp (hcert i j h))).elim
end SixForest
open Finset SimpleGraph
open scoped Classical
namespace BSeven
def pairBit (i j : Fin 7) : Fin 21 :=
  let a := (min i j).val
  let b := (max i j).val
  Fin.ofNat 21 (a*(13-a)/2+b-a-1)
def code (e : Fin 38) : Nat := ![0,1,3,7,15,31,63,68,69,76,77,92,93,124,125,202,216,217,218,248,249,250,498,2320,2321,2323,2352,2353,2355,2388,2416,2417,2420,2856,2858,6820,6824,44336] e
def core (e : Fin 38) (i j : Fin 7) : Bool :=
  if i=j then false else (code e).testBit (pairBit i j).val
def need (e : Fin 38) : Fin 7→Nat := ![![2,2,2,2,2,2,2],![1,1,2,2,2,2,2],![0,1,1,2,2,2,2],![0,1,1,1,2,2,2],![0,1,1,1,1,2,2],![0,1,1,1,1,1,2],![0,1,1,1,1,1,1],![1,1,1,1,2,2,2],![0,0,1,1,2,2,2],![0,1,1,1,1,2,2],![0,0,1,1,1,2,2],![0,1,1,1,1,1,2],![0,0,1,1,1,1,2],![0,1,1,1,1,1,1],![0,0,1,1,1,1,1],![0,0,0,1,1,2,2],![0,0,1,1,1,1,2],![0,0,1,1,1,1,2],![0,0,0,1,1,1,2],![0,0,1,1,1,1,1],![0,0,1,1,1,1,1],![0,0,0,1,1,1,1],![0,0,0,1,1,1,1],![1,1,1,1,1,1,2],![0,0,1,1,1,1,2],![0,0,0,1,1,1,2],![0,1,1,1,1,1,1],![0,0,1,1,1,1,1],![0,0,0,1,1,1,1],![0,0,0,0,1,1,2],![0,0,0,1,1,1,1],![0,0,0,1,1,1,1],![0,0,0,0,1,1,1],![0,0,1,1,0,1,1],![0,0,0,1,0,1,1],![0,0,0,0,1,1,1],![0,0,0,0,0,1,1],![0,0,0,0,0,0,0]] e
def eligible (e : Fin 38) (a b c d f q r : Fin 6) : Bool :=
  decide (a.val+b.val+c.val+d.val+f.val+q.val+r.val≤5) &&
  decide (need e 0≤a.val) && decide (need e 1≤b.val) && decide (need e 2≤c.val) && decide (need e 3≤d.val) && decide (need e 4≤f.val) && decide (need e 5≤q.val) && decide (need e 6≤r.val)
def edge (e : Fin 38) (a b c d f q r : Fin 6) (i j : Fin 12) : Bool :=
  if i=j then false else
  let u := (min i j).val
  let v := (max i j).val
  if v<7 then core e (Fin.ofNat 7 u) (Fin.ofNat 7 v)
  else if u=0 then decide (v<7+a.val)
  else if u=1 then decide (7+a.val≤v ∧ v<7+a.val+b.val)
  else if u=2 then decide (7+a.val+b.val≤v ∧ v<7+a.val+b.val+c.val)
  else if u=3 then decide (7+a.val+b.val+c.val≤v ∧ v<7+a.val+b.val+c.val+d.val)
  else if u=4 then decide (7+a.val+b.val+c.val+d.val≤v ∧ v<7+a.val+b.val+c.val+d.val+f.val)
  else if u=5 then decide (7+a.val+b.val+c.val+d.val+f.val≤v ∧ v<7+a.val+b.val+c.val+d.val+f.val+q.val)
  else if u=6 then decide (7+a.val+b.val+c.val+d.val+f.val+q.val≤v ∧ v<7+a.val+b.val+c.val+d.val+f.val+q.val+r.val)
  else
    let s := 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val
    decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
def decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n/16^i%16)
def good (e : Fin 38) (a b c d f q r : Fin 6) (n : Nat) : Prop :=
  Function.Injective (fun i : Fin 11=>decode n i.val) ∧
  ∀ i j : Fin 11, edge e a b c d f q r (decode n i.val) (decode n j.val)=true → FiveCore.mask i j=true
instance (e : Fin 38) (a b c d f q r : Fin 6) (n : Nat) : Decidable (good e a b c d f q r n) := by unfold good;infer_instance
end BSeven
open Finset
open scoped Classical
namespace BSeven
def gen (e : Fin 38) (a : Fin 6) : List (Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6) :=
  (((List.range (6-a.val)).flatMap fun b =>
    (List.range (6-a.val-b)).flatMap fun c =>
    (List.range (6-a.val-b-c)).flatMap fun d =>
    (List.range (6-a.val-b-c-d)).flatMap fun f =>
    (List.range (6-a.val-b-c-d-f)).flatMap fun q =>
    (List.range (6-a.val-b-c-d-f-q)).map fun r =>
      (Fin.ofNat 6 b,Fin.ofNat 6 c,Fin.ofNat 6 d,Fin.ofNat 6 f,Fin.ofNat 6 q,Fin.ofNat 6 r))).filter
        (fun (b,c,d,f,q,r)=>eligible e a b c d f q r)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem gen_complete (e : Fin 38) (a b c d f q r : Fin 6) (h : eligible e a b c d f q r=true) :
    (b,c,d,f,q,r)∈gen e a := by
  have hh := h
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨hs,ha⟩,hb⟩,hc⟩,hd⟩,hf⟩,hq⟩,hr⟩
  apply List.mem_filter.mpr
  refine ⟨?_,h⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨d.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨r.val,List.mem_range.mpr (by omega),?_⟩
  simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt c.isLt,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt q.isLt,Nat.mod_eq_of_lt r.isLt]

def listGood (e : Fin 38) (a : Fin 6) (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) : Prop :=
  rows.map Prod.fst=gen e a ∧
  rows.all (fun r=>decide (good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2.1 r.1.2.2.2.2.2 r.2))=true
instance (e : Fin 38) (a : Fin 6) (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) :
    Decidable (listGood e a rows) := by unfold listGood;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem list_complete (e : Fin 38) (a b c d f q r : Fin 6) (h : eligible e a b c d f q r=true)
    (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) (ok : listGood e a rows) :
    ∃ n, good e a b c d f q r n := by
  obtain ⟨he,ha⟩:=ok
  have hm := gen_complete e a b c d f q r h
  rw [←he] at hm
  obtain ⟨z,hz,heq⟩:=List.mem_map.mp hm
  have hg:=List.all_eq_true.mp ha z hz
  have hg' : good e a z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.1.2.2.2.2.2 z.2 := of_decide_eq_true hg
  exact ⟨z.2,by simpa only [heq] using hg'⟩
end BSeven
namespace BSeven
def listRows0 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck0 (a : Fin 6) : listGood 0 a (listRows0 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows1 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck1 (a : Fin 6) : listGood 1 a (listRows1 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows2 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck2 (a : Fin 6) : listGood 2 a (listRows2 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows3 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck3 (a : Fin 6) : listGood 3 a (listRows3 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows4 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck4 (a : Fin 6) : listGood 4 a (listRows4 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows5 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck5 (a : Fin 6) : listGood 5 a (listRows5 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows6 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck6 (a : Fin 6) : listGood 6 a (listRows6 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows7 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck7 (a : Fin 6) : listGood 7 a (listRows7 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows8 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck8 (a : Fin 6) : listGood 8 a (listRows8 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows9 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck9 (a : Fin 6) : listGood 9 a (listRows9 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows10 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck10 (a : Fin 6) : listGood 10 a (listRows10 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows11 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck11 (a : Fin 6) : listGood 11 a (listRows11 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows12 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck12 (a : Fin 6) : listGood 12 a (listRows12 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows13 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck13 (a : Fin 6) : listGood 13 a (listRows13 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows14 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,1,1,1,1,1),9577796426313)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck14 (a : Fin 6) : listGood 14 a (listRows14 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows15 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck15 (a : Fin 6) : listGood 15 a (listRows15 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows16 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck16 (a : Fin 6) : listGood 16 a (listRows16 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows17 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck17 (a : Fin 6) : listGood 17 a (listRows17 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows18 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,2),8481106053153)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck18 (a : Fin 6) : listGood 18 a (listRows18 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows19 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,1,1,1,1,1),8259681409609)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck19 (a : Fin 6) : listGood 19 a (listRows19 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows20 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,1,1,1,1,1),8478285912649)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck20 (a : Fin 6) : listGood 20 a (listRows20 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows21 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,1),12810100942641),((0,0,1,1,1,2),8336607750753),((0,0,1,1,2,1),8478341605713),((0,0,1,2,1,1),8478360414273),((0,0,2,1,1,1),9577871919393),((0,1,1,1,1,1),8259681409609),((1,0,1,1,1,1),8261028123140)],[((0,0,1,1,1,1),8481043392561)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck21 (a : Fin 6) : listGood 21 a (listRows21 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows22 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,1),12810100961811),((0,0,1,1,1,2),8263941761898),((0,0,1,1,2,1),8263976364633),((0,0,1,2,1,1),11776920987976),((0,0,2,1,1,1),11776955590711),((0,1,1,1,1,1),8334436166224),((1,0,1,1,1,1),8334446338565)],[((0,0,1,1,1,1),8481043415571)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck22 (a : Fin 6) : listGood 22 a (listRows22 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows23 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck23 (a : Fin 6) : listGood 23 a (listRows23 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows24 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck24 (a : Fin 6) : listGood 24 a (listRows24 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows25 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,2),8479769641473)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck25 (a : Fin 6) : listGood 25 a (listRows25 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows26 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck26 (a : Fin 6) : listGood 26 a (listRows26 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows27 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,1,1,1,1,1),8261028104449)],[],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck27 (a : Fin 6) : listGood 27 a (listRows27 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows28 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,1),12809896673841),((0,0,1,1,1,2),8336573733738),((0,0,1,1,2,1),8478307654233),((0,0,1,2,1,1),10494336475397),((0,0,2,1,1,1),9326139908613),((0,1,1,1,1,1),8261028104449),((1,0,1,1,1,1),8334042544130)],[((0,0,1,1,1,1),8480854917681)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck28 (a : Fin 6) : listGood 28 a (listRows28 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows29 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,0,1,1,2),12667912274721),((0,0,0,1,1,3),8268399975017),((0,0,0,1,2,2),8478830180432),((0,0,0,2,1,2),10678105024321),((0,0,1,1,1,2),8481106044993),((0,1,0,1,1,2),8481088289104),((1,0,0,1,1,2),8266124513840)],[((0,0,0,1,1,2),8338870518561)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck29 (a : Fin 6) : listGood 29 a (listRows29 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows30 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,1),12810099836961),((0,0,1,1,1,2),8266505148768),((0,0,1,1,2,1),8266236652368),((0,0,1,2,1,1),8481034283073),((0,0,2,1,1,1),10680057468722),((0,1,1,1,1,1),8262330182224),((1,0,1,1,1,1),8335326866000)],[((0,0,1,1,1,1),8481042286881)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck30 (a : Fin 6) : listGood 30 a (listRows30 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows31 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,1,1,1),12810099836961),((0,0,1,1,1,2),8266504493673),((0,0,1,1,2,1),8266236062043),((0,0,1,2,1,1),8334418668378),((0,0,2,1,1,1),9432062142213),((0,1,1,1,1,1),8261028104449),((1,0,1,1,1,1),8335326866000)],[((0,0,1,1,1,1),8481042286881)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck31 (a : Fin 6) : listGood 31 a (listRows31 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows32 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,0,1,1,1),8497215643907),((0,0,0,1,1,2),12667912274721),((0,0,0,1,1,3),12822424737840),((0,0,0,1,2,1),12809628304161),((0,0,0,1,2,2),10396909058656),((0,0,0,1,3,1),11649898670896),((0,0,0,2,1,1),12809896665921),((0,0,0,2,1,2),9326162157827),((0,0,0,2,2,1),9321584140547),((0,0,0,3,1,1),10477231218947),((0,0,1,1,1,1),12810099836961),((0,0,1,1,1,2),8266505148768),((0,0,1,1,2,1),8266236652368),((0,0,1,2,1,1),8481034283073),((0,0,2,1,1,1),9288204118608),((0,1,0,1,1,1),12809896674081),((0,1,0,1,1,2),8263941765994),((0,1,0,1,2,1),8263976368729),((0,1,0,2,1,1),8480732063809),((0,1,1,1,1,1),8332695853624),((0,2,0,1,1,1),9326139908869),((1,0,0,1,1,1),12810100946706),((1,0,0,1,1,2),8266626120290),((1,0,0,1,2,1),8266392287570),((1,0,0,2,1,1),8334574901810),((1,0,1,1,1,1),8335111772210),((1,1,0,1,1,1),8334042540035),((2,0,0,1,1,1),9433554167555)],[((0,0,0,1,1,1),12809867182881),((0,0,0,1,1,2),8338870518561),((0,0,0,1,2,1),8480586548001),((0,0,0,2,1,1),8480854909761),((0,0,1,1,1,1),8481042286881),((0,1,0,1,1,1),8480854917921),((1,0,0,1,1,1),8481043396626)],[((0,0,0,1,1,1),9580321260321)],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck32 (a : Fin 6) : listGood 32 a (listRows32 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows33 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,1,1,0,1,1),12809792866641),((0,1,1,0,1,2),8262331222624),((0,1,1,0,2,1),8262097324369),((0,1,1,1,1,1),8262348007744),((0,1,2,0,1,1),8330262178624),((0,2,1,0,1,1),10456002554688),((1,1,1,0,1,1),8407719889760)],[((0,1,1,0,1,1),8480734333521)],[],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck33 (a : Fin 6) : listGood 33 a (listRows33 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows34 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,1,0,1,1),8497215640068),((0,0,1,0,1,2),12810129131601),((0,0,1,0,1,3),8267880933993),((0,0,1,0,2,1),12810129131601),((0,0,1,0,2,2),8478310090833),((0,0,1,0,3,1),11649747793666),((0,0,1,1,1,1),12810129135681),((0,0,1,1,1,2),8478310094913),((0,0,1,1,2,1),8263819508313),((0,0,1,2,1,1),8405710285128),((0,0,2,0,1,1),12809896281906),((0,0,2,0,1,2),9326162153988),((0,0,2,0,2,1),9321175429638),((0,0,2,1,1,1),9506559137538),((0,0,3,0,1,1),10477231215108),((0,1,1,0,1,1),12809792866641),((0,1,1,0,1,2),8262331222624),((0,1,1,0,2,1),8262097324369),((0,1,1,1,1,1),8262348007744),((0,1,2,0,1,1),8330262178624),((0,2,1,0,1,1),9322550618944),((1,0,1,0,1,1),12809094244116),((1,0,1,0,1,2),8337475251050),((1,0,1,0,2,1),8407056135170),((1,0,1,1,1,1),8407055874050),((1,0,2,0,1,1),8480748644405),((1,1,1,0,1,1),8407054694660),((2,0,1,0,1,1),9507307926530)],[((0,0,1,0,1,1),12612812294481),((0,0,1,0,1,2),8481087310161),((0,0,1,0,2,1),8481087310161),((0,0,1,1,1,1),8481087314241),((0,0,2,0,1,1),8480854460466),((0,1,1,0,1,1),8480734333521),((1,0,1,0,1,1),8479785035796)],[((0,0,1,0,1,1),9318840814161)],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck34 (a : Fin 6) : listGood 34 a (listRows34 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows35 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,0,1,1,1),8498000781872),((0,0,0,1,1,2),12810130184241),((0,0,0,1,1,3),12822746648625),((0,0,0,1,2,1),12736847309360),((0,0,0,1,2,2),10494658232626),((0,0,0,1,3,1),11651025887536),((0,0,0,2,1,1),12663598967344),((0,0,0,2,1,2),9326964003377),((0,0,0,2,2,1),9323188150832),((0,0,0,3,1,1),10478551130672),((0,0,1,1,1,1),12810146961201),((0,0,1,1,1,2),8337741261408),((0,0,1,1,2,1),8479474067793),((0,0,1,2,1,1),8479775987778),((0,0,2,1,1,1),9577950189348),((0,1,0,1,1,1),12809094305571),((0,1,0,1,1,2),8266626185824),((0,1,0,1,2,1),8266392287569),((0,1,0,2,1,1),8334557145904),((0,1,1,1,1,1),8335362451504),((0,2,0,1,1,1),9322567396144),((1,0,0,1,1,1),12808810211091),((1,0,0,1,1,2),8339622869600),((1,0,0,1,2,1),8407805487920),((1,0,0,2,1,1),8407857772610),((1,0,1,1,1,1),8408359135280),((1,1,0,1,1,1),8407055861795),((2,0,0,1,1,1),9318556658480)],[((0,0,0,1,1,1),12735796881155),((0,0,0,1,1,2),8481088362801),((0,0,0,1,2,1),8481088354641),((0,0,0,2,1,1),8480854456386),((0,0,1,1,1,1),8481105139761),((0,1,0,1,1,1),8479785097251),((1,0,0,1,1,1),8479501002771)],[((0,0,0,1,1,1),9318841866801)],[],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck35 (a : Fin 6) : listGood 35 a (listRows35 a) := by fin_cases a <;> decide
end BSeven
namespace BSeven
def listRows36 (a : Fin 6) : List ((Fin 6×Fin 6×Fin 6×Fin 6×Fin 6×Fin 6)×Nat) := ![[((0,0,0,0,1,1),12822729873201),((0,0,0,0,1,2),8497881303136),((0,0,0,0,1,3),12597728004456),((0,0,0,0,1,4),12822629209905),((0,0,0,0,2,1),10696620390225),((0,0,0,0,2,2),12808206432081),((0,0,0,0,2,3),8877767359081),((0,0,0,0,3,1),12808197060695),((0,0,0,0,3,2),12112129271895),((0,0,0,0,4,1),11649850436416),((0,0,0,1,1,1),8497750102577),((0,0,0,1,1,2),12810130184241),((0,0,0,1,1,3),12822495965250),((0,0,0,1,2,1),12810130176081),((0,0,0,1,2,2),10494658228546),((0,0,0,1,3,1),11650924177216),((0,0,0,2,1,1),12809896277826),((0,0,0,2,1,2),9439114635872),((0,0,0,2,2,1),9327065248337),((0,0,0,3,1,1),10478300451377),((0,0,1,0,1,1),8498000781888),((0,0,1,0,1,2),12668663646560),((0,0,1,0,1,3),12822629209905),((0,0,1,0,2,1),12736846260800),((0,0,1,0,2,2),12822495969330),((0,0,1,0,3,1),11650021212466),((0,0,1,1,1,1),12810146961201),((0,0,1,1,1,2),12818602678065),((0,0,1,1,2,1),11646629210176),((0,0,1,2,1,1),10495296229937),((0,0,2,0,1,1),12736899598130),((0,0,2,0,1,2),9318759547488),((0,0,2,0,2,1),9580579137873),((0,0,2,1,1,1),9323054457408),((0,0,3,0,1,1),10478551130688),((0,1,0,0,1,1),8497677945184),((0,1,0,0,1,2),12809078772771),((0,1,0,0,1,3),8270816889184),((0,1,0,0,2,1),12736365265700),((0,1,0,0,2,2),7974066731089),((0,1,0,0,3,1),8481017509969),((0,1,0,1,1,1),12809094305571),((0,1,0,1,1,2),8339536365664),((0,1,0,1,2,1),8480480704849),((0,1,0,2,1,1),8408255785024),((0,1,1,0,1,1),12736365004580),((0,1,1,0,1,2),8338731125344),((0,1,1,0,2,1),8481017509969),((0,1,1,1,1,1),8407450609984),((0,1,2,0,1,1),8481017518129),((0,2,0,0,1,1),12676949559904),((0,2,0,0,1,2),9292515854944),((0,2,0,0,2,1),9297363351889),((0,2,0,1,1,1),9292784298304),((0,2,1,0,1,1),9297363360049),((0,3,0,0,1,1),10478194740064),((1,0,0,0,1,1),8497679984960),((1,0,0,0,1,2),12809078776851),((1,0,0,0,1,3),12821954045715),((1,0,0,0,2,1),12808703015256),((1,0,0,0,2,2),8337127852640),((1,0,0,0,3,1),8478870092120),((1,0,0,1,1,1),12809094309651),((1,0,0,1,1,2),7914421000805),((1,0,0,1,2,1),8405848385600),((1,0,0,2,1,1),8407857772610),((1,0,1,0,1,1),12809094244116),((1,0,1,0,1,2),8339621825120),((1,0,1,0,2,1),8407804439360),((1,0,1,1,1,1),8408341309760),((1,0,2,0,1,1),8407857776690),((1,1,0,0,1,1),12736844244516),((1,1,0,0,1,2),9073041511189),((1,1,0,0,2,1),8407056122660),((1,1,0,1,1,1),8407055861795),((1,1,1,0,1,1),8407055796260),((1,2,0,0,1,1),10494121363219),((2,0,0,0,1,1),12809809401621),((2,0,0,0,1,2),9439116675680),((2,0,0,0,2,1),9321575508800),((2,0,0,1,1,1),9507836160320),((2,0,1,0,1,1),9318555609920),((2,1,0,0,1,1),9507307914020),((3,0,0,0,1,1),10478196779840)],[((0,0,0,0,1,1),8497966241841),((0,0,0,0,1,2),12666701642345),((0,0,0,0,1,3),8268401035881),((0,0,0,0,2,1),12736365273860),((0,0,0,0,2,2),8478880512081),((0,0,0,0,3,1),11649747724036),((0,0,0,1,1,1),12736365078275),((0,0,0,1,1,2),8481088362801),((0,0,0,1,2,1),8481088354641),((0,0,0,2,1,1),8480854456386),((0,0,1,0,1,1),12736365012740),((0,0,1,0,1,2),8478880520241),((0,0,1,0,2,1),7982871066966),((0,0,1,1,1,1),8481105139761),((0,0,2,0,1,1),8480854460466),((0,1,0,0,1,1),12809857701155),((0,1,0,0,1,2),8479769629731),((0,1,0,0,2,1),9008599118854),((0,1,0,1,1,1),8479785097251),((0,1,1,0,1,1),8479785031716),((0,2,0,0,1,1),10490110621444),((1,0,0,0,1,1),12809867174931),((1,0,0,0,1,2),8479769633811),((1,0,0,0,2,1),9506567693060),((1,0,0,1,1,1),8479785101331),((1,0,1,0,1,1),9506567431940),((1,1,0,0,1,1),8407802426916),((2,0,0,0,1,1),8480750807061)],[((0,0,0,0,1,1),12736778249990),((0,0,0,0,1,2),9326156732721),((0,0,0,0,2,1),9580583205201),((0,0,0,1,1,1),9318841866801),((0,0,1,0,1,1),9580583213361),((0,1,0,0,1,1),9580321248291),((1,0,0,0,1,1),10606474475270)],[((0,0,0,0,1,1),10478483036721)],[],[]] a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem listCheck36 (a : Fin 6) : listGood 36 a (listRows36 a) := by fin_cases a <;> decide
end BSeven
open Finset
open scoped Classical
namespace BSeven
def genC7 (a b c : Fin 6) : List (Fin 6×Fin 6×Fin 6×Fin 6) :=
  (((List.range (6-a.val-b.val-c.val)).flatMap fun d =>
    (List.range (6-a.val-b.val-c.val-d)).flatMap fun f =>
    (List.range (6-a.val-b.val-c.val-d-f)).flatMap fun q =>
    (List.range (6-a.val-b.val-c.val-d-f-q)).map fun r =>
      (Fin.ofNat 6 d,Fin.ofNat 6 f,Fin.ofNat 6 q,Fin.ofNat 6 r))).filter
        (fun (d,f,q,r)=>eligible 37 a b c d f q r)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem genC7_complete (a b c d f q r : Fin 6) (h : eligible 37 a b c d f q r=true) :
    (d,f,q,r)∈genC7 a b c := by
  have hh := h
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨hs,ha⟩,hb⟩,hc⟩,hd⟩,hf⟩,hq⟩,hr⟩
  apply List.mem_filter.mpr
  refine ⟨?_,h⟩
  apply List.mem_flatMap.mpr
  refine ⟨d.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨r.val,List.mem_range.mpr (by omega),?_⟩
  simp [Fin.ofNat,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt q.isLt,Nat.mod_eq_of_lt r.isLt]

def c7Good (a b c : Fin 6) (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) : Prop :=
  rows.map Prod.fst=genC7 a b c ∧
  rows.all (fun z=>decide (good 37 a b c z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2))=true
instance (a b c : Fin 6) (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) :
    Decidable (c7Good a b c rows) := by unfold c7Good;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7_complete (a b c d f q r : Fin 6) (h : eligible 37 a b c d f q r=true)
    (rows : List ((Fin 6×Fin 6×Fin 6×Fin 6)×Nat)) (ok : c7Good a b c rows) :
    ∃ n, good 37 a b c d f q r n := by
  obtain ⟨he,ha⟩:=ok
  have hm := genC7_complete a b c d f q r h
  rw [←he] at hm
  obtain ⟨z,hz,heq⟩:=List.mem_map.mp hm
  have hg:=List.all_eq_true.mp ha z hz
  have hg' : good 37 a b c z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 := of_decide_eq_true hg
  exact ⟨z.2,by simpa only [heq] using hg'⟩
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_0 : c7Good 0 0 0 [((0,0,0,0),12822747690516),((0,0,0,1),8497996779570),((0,0,0,2),12822711060321),((0,0,0,3),10478547128370),((0,0,0,4),12822743633970),((0,0,0,5),12822743633970),((0,0,1,0),8497997766721),((0,0,1,1),12822442633281),((0,0,1,2),10696483156050),((0,0,1,3),12822491967570),((0,0,1,4),12822491967570),((0,0,2,0),12822726850386),((0,0,2,1),9597492609121),((0,0,2,2),12247774624096),((0,0,2,3),12182845822800),((0,0,3,0),10478548115521),((0,0,3,1),12750267039841),((0,0,3,2),10049019804256),((0,0,4,0),12822744621121),((0,0,4,1),11651023847521),((0,0,5,0),12822744621121),((0,1,0,0),8497998750032),((0,1,0,1),12822426839120),((0,1,0,2),10696482169155),((0,1,0,3),12822490980675),((0,1,0,4),12822490980675),((0,1,1,0),12822711068481),((0,1,1,1),7914422053217),((0,1,1,2),12312200116577),((0,1,1,3),12817026553665),((0,1,2,0),8497884313682),((0,1,2,1),12621052917842),((0,1,2,2),10049003031136),((0,1,3,0),12822492962881),((0,1,3,1),11662990059331),((0,1,4,0),12822492962881),((0,2,0,0),12822725863235),((0,2,0,1),9597493596512),((0,2,0,2),12312200116577),((0,2,0,3),12118420330305),((0,2,1,0),10696622417731),((0,2,1,1),12758206719811),((0,2,1,2),9013950446177),((0,2,2,0),12677155928402),((0,2,2,1),9327081437522),((0,2,3,0),12822631229251),((0,3,0,0),10478549098832),((0,3,0,1),12750268027232),((0,3,0,2),10113445296737),((0,3,1,0),12750268031312),((0,3,1,1),10494507235922),((0,3,2,0),10478401108562),((0,4,0,0),12822745604432),((0,4,0,1),11651024834912),((0,4,1,0),11651024838992),((0,5,0,0),12822745604432),((1,0,0,0),8497999729248),((1,0,0,1),12822726858546),((1,0,0,2),8497900046433),((1,0,0,3),12822491975730),((1,0,0,4),12822491975730),((1,0,1,0),12822411040864),((1,0,1,1),7978864388178),((1,0,1,2),12612747151713),((1,0,1,3),12818603710260),((1,0,2,0),10696482230836),((1,0,2,1),12376390793298),((1,0,2,2),12183063930960),((1,0,3,0),12822491042356),((1,0,3,1),11661933053746),((1,0,4,0),12822491042356),((1,1,0,0),12821106792246),((1,1,0,1),8497999729248),((1,1,0,2),12661952764521),((1,1,0,3),12116816042295),((1,1,1,0),9597493600592),((1,1,1,1),12661952768601),((1,1,1,2),12821827102785),((1,1,2,0),12589224520281),((1,1,2,1),11662455478066),((1,1,3,0),12120841464136),((1,2,0,0),8497900054593),((1,2,0,1),12807947123016),((1,2,0,2),10389612628577),((1,2,1,0),12803668932936),((1,2,1,1),10495312541522),((1,2,2,0),10390085864282),((1,3,0,0),12507789556040),((1,3,0,1),11651024834912),((1,3,1,0),11651024838992),((1,4,0,0),12822745604432),((2,0,0,0),12822709147444),((2,0,0,1),10696621430580),((2,0,0,2),12677171661153),((2,0,0,3),12822630242100),((2,0,1,0),9597494583888),((2,0,1,1),12822630242100),((2,0,1,2),9318775671393),((2,0,2,0),12376625674578),((2,0,2,1),9078141122898),((2,0,3,0),12122714314546),((2,1,0,0),10696639141682),((2,1,0,1),12808214583351),((2,1,0,2),9432055446378),((2,1,1,0),12803936393271),((2,1,1,1),9323070638433),((2,1,2,0),9431850646098),((2,2,0,0),12512486660151),((2,2,0,1),9325722544713),((2,2,1,0),11662452201527),((2,3,0,0),8955376663113),((3,0,0,0),10478550078048),((3,0,0,1),12750269010528),((3,0,0,2),10478416841313),((3,0,1,0),12750269014608),((3,0,1,1),10490228001633),((3,0,2,0),10177870854738),((3,1,0,0),12439322732599),((3,1,0,1),10478550078048),((3,1,1,0),10478550082128),((3,2,0,0),12189738575927),((4,0,0,0),12822746583648),((4,0,0,1),11651025818208),((4,0,1,0),11651025822288),((4,1,0,0),11650019185248),((5,0,0,0),12822746583648)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_0 (d f q r : Fin 6) (h : eligible 37 0 0 0 d f q r=true) : ∃ n, good 37 0 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_1 : c7Good 0 0 1 [((0,0,0,0),8498000708449),((0,0,0,1),12822725871395),((0,0,0,2),8497915844704),((0,0,0,3),12822490988835),((0,0,0,4),12822490988835),((0,0,1,0),12821358511910),((0,0,1,1),8498000708449),((0,0,1,2),12665978309225),((0,0,1,3),12181509048615),((0,0,2,0),8497915848784),((0,0,2,1),12807662893400),((0,0,2,2),10385570368096),((0,0,3,0),12511831816536),((0,0,3,1),11651023847521),((0,0,4,0),12822744621121),((0,1,0,0),12822395242593),((0,1,0,1),8043288963139),((0,1,0,2),12612762949984),((0,1,0,3),12818619500325),((0,1,1,0),10696735809601),((0,1,1,1),12734697794120),((0,1,1,2),12817280416080),((0,1,2,0),12661667560025),((0,1,2,1),11662990059331),((0,1,3,0),12822744621121),((0,2,0,0),10696483275557),((0,2,0,1),12440815368259),((0,2,0,2),12118638438465),((0,2,1,0),12585232525640),((0,2,1,1),10494243309347),((0,2,2,0),12585065883976),((0,3,0,0),12822492087077),((0,3,0,1),11662184777507),((0,3,1,0),11089764038747),((0,4,0,0),12822492087077),((1,0,0,0),12821828159265),((1,0,0,1),8497647409504),((1,0,0,2),12657927215721),((1,0,0,3),12821828159265),((1,0,1,0),8497647413584),((1,0,1,1),12735243229236),((1,0,1,2),9288828340833),((1,0,2,0),12803961787956),((1,0,2,1),9078141122898),((1,0,3,0),12822095468596),((1,1,0,0),9596874811713),((1,1,0,1),12731233470245),((1,1,0,2),8262330178144),((1,1,1,0),12731224074021),((1,1,1,1),8262330178144),((1,1,2,0),8262330182224),((1,2,0,0),12799951963685),((1,2,0,1),8043054074179),((1,2,1,0),9288593467713),((1,3,0,0),12822113355557),((2,0,0,0),8497945516084),((2,0,0,1),12808248121656),((2,0,0,2),10388323191393),((2,0,1,0),12726651478352),((2,0,1,1),10493701945938),((2,0,2,0),10177870854738),((2,1,0,0),12512488741176),((2,1,0,1),8041984694584),((2,1,1,0),8474072492344),((2,2,0,0),8041141472074),((3,0,0,0),12189738629432),((3,0,0,1),11648609901408),((3,0,1,0),11648294349648),((3,1,0,0),8041276291384),((4,0,0,0),12822744732678)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_1 (d f q r : Fin 6) (h : eligible 37 0 0 1 d f q r=true) : ∃ n, good 37 0 0 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_2 : c7Good 0 0 2 [((0,0,0,0),12822693414693),((0,0,0,1),10696637220645),((0,0,0,2),12677187459424),((0,0,0,3),12822646032165),((0,0,1,0),10696622425891),((0,0,1,1),12808465258535),((0,0,1,2),9436097772394),((0,0,2,0),12508459145255),((0,0,2,1),9325470825049),((0,0,3,0),9019533785689),((0,1,0,0),9597495567169),((0,1,0,1),12822646032165),((0,1,0,2),9318791469664),((0,1,1,0),12731189405735),((0,1,1,1),9318791469664),((0,1,2,0),12822109161511),((0,2,0,0),12441050249539),((0,2,0,1),9142565697859),((0,2,1,0),9573851887939),((0,3,0,0),12191432808227),((1,0,0,0),10696684603173),((1,0,0,1),12808549124135),((1,0,0,2),9430527728224),((1,0,1,0),12508464367655),((1,0,1,1),10176583501863),((1,0,2,0),10175454935898),((1,1,0,0),12653937975361),((1,1,0,1),9325722573379),((1,1,1,0),10600348760103),((1,2,0,0),9142767032899),((2,0,0,0),12181500696615),((2,0,0,1),9325470833209),((2,0,1,0),12121070139961),((2,1,0,0),12190090631207),((3,0,0,0),9140787968569)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_2 (d f q r : Fin 6) (h : eligible 37 0 0 2 d f q r=true) : ∃ n, good 37 0 0 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_3 : c7Good 0 0 3 [((0,0,0,0),10478551057249),((0,0,0,1),12750269989729),((0,0,0,2),10478432639584),((0,0,1,0),12375149881383),((0,0,1,1),10478551057249),((0,0,2,0),12121271805991),((0,1,0,0),12750269997889),((0,1,0,1),10490243799904),((0,1,1,0),10478299407169),((0,2,0,0),10242295429699),((1,0,0,0),12121271805991),((1,0,0,1),10476403575649),((1,0,1,0),11275638257703),((1,1,0,0),10475519830849),((2,0,0,0),12375149881383)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_3 (d f q r : Fin 6) (h : eligible 37 0 0 3 d f q r=true) : ∃ n, good 37 0 0 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_4 : c7Good 0 0 4 [((0,0,0,0),12822747562849),((0,0,0,1),11651026797409),((0,0,1,0),11650020164449),((0,1,0,0),11651026805569),((1,0,0,0),11650018313494)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_4 (d f q r : Fin 6) (h : eligible 37 0 0 4 d f q r=true) : ∃ n, good 37 0 0 4 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_0_5 : c7Good 0 0 5 [((0,0,0,0),12822747562849)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_0_5 (d f q r : Fin 6) (h : eligible 37 0 0 5 d f q r=true) : ∃ n, good 37 0 0 5 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_0_5
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_0 (c d f q r : Fin 6) (h : eligible 37 0 0 c d f q r=true) : ∃ n, good 37 0 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_0_0 _ _ _ _ h
  · exact c7Exists_0_0_1 _ _ _ _ h
  · exact c7Exists_0_0_2 _ _ _ _ h
  · exact c7Exists_0_0_3 _ _ _ _ h
  · exact c7Exists_0_0_4 _ _ _ _ h
  · exact c7Exists_0_0_5 _ _ _ _ h
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_1_0 : c7Good 0 1 0 [((0,0,0,0),8498001753170),((0,0,0,1),12821610235669),((0,0,0,2),8497931638880),((0,0,0,3),12447154600296),((0,0,0,4),12822743633970),((0,0,1,0),12822709155604),((0,0,1,1),8497750094930),((0,0,1,2),12665913178729),((0,0,1,3),12822743625810),((0,0,2,0),8497931642960),((0,0,2,1),12807711242584),((0,0,2,2),12580551239760),((0,0,3,0),12822491050516),((0,0,3,1),11146676799511),((0,0,4,0),12822491050516),((0,1,0,0),12822096656146),((0,1,0,1),8497663203680),((0,1,0,2),12807988323651),((0,1,0,3),12821826971715),((0,1,1,0),8497663207760),((0,1,1,1),12807988127811),((0,1,1,2),9013950446177),((0,1,2,0),12661952768601),((0,1,2,1),9284299536722),((0,1,3,0),12822096656146),((0,2,0,0),8497962231875),((0,2,0,1),12730678006368),((0,2,0,2),10113445296737),((0,2,1,0),12803685706056),((0,2,1,1),10489154272097),((0,2,2,0),10384029268562),((0,3,0,0),12253911480648),((0,3,0,1),11648545938272),((0,3,1,0),11648340486992),((0,4,0,0),12822743753477),((1,0,0,0),12822379509842),((1,0,0,1),10696734822450),((1,0,0,2),12657356798569),((1,0,0,3),12822743633970),((1,0,1,0),8112007456820),((1,0,1,1),12807711250744),((1,0,1,2),12822630242100),((1,0,2,0),12612778748240),((1,0,2,1),11648797592416),((1,0,3,0),12818635294486),((1,1,0,0),10696370706482),((1,1,0,1),12658495825686),((1,1,0,2),8335326861920),((1,1,1,0),12658504173334),((1,1,1,1),8335058430800),((1,1,2,0),8335326866000),((1,2,0,0),12447762180681),((1,2,0,1),8478351657545),((1,2,1,0),8110433577545),((1,3,0,0),8109743114825),((2,0,0,0),10696484258838),((2,0,0,1),12581207038264),((2,0,0,2),12581038369080),((2,0,1,0),12509533861940),((2,0,1,1),10489697797908),((2,0,2,0),12122932422706),((2,1,0,0),12727238460694),((2,1,0,1),11483054364722),((2,1,1,0),8111504140340),((2,2,0,0),8110161963320),((3,0,0,0),12822493070358),((3,0,0,1),11154188486763),((3,0,1,0),11662452229908),((3,1,0,0),11649338836758),((4,0,0,0),12822493070358)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_1_0 (d f q r : Fin 6) (h : eligible 37 0 1 0 d f q r=true) : ∃ n, good 37 0 1 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_1_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_1_1 : c7Good 0 1 1 [((0,0,0,0),12822661826326),((0,0,0,1),8497962240035),((0,0,0,2),12653364791913),((0,0,0,3),12820863600675),((0,0,1,0),9597457151764),((0,0,1,1),12735704770326),((0,0,1,2),8336668052330),((0,0,2,0),12580636605017),((0,0,2,1),9577895836249),((0,0,3,0),12821148874516),((0,1,0,0),8497748182565),((0,1,0,1),12730677484128),((0,1,0,2),12816268622145),((0,1,1,0),12654590203668),((0,1,1,1),8405387537225),((0,1,2,0),8332340530010),((0,2,0,0),12653785348681),((0,2,0,1),12118923639105),((0,2,1,0),8255922268745),((0,3,0,0),12822743745317),((1,0,0,0),9596990391574),((1,0,0,1),12581308373027),((1,0,0,2),9427541392234),((1,0,1,0),12726666619472),((1,0,1,1),9577895844409),((1,0,2,0),12811989453106),((1,1,0,0),12581207050546),((1,1,0,1),8401924261925),((1,1,1,0),9428706592534),((1,2,0,0),10455298964298),((2,0,0,0),12581038361145),((2,0,0,1),9282688932409),((2,0,1,0),12123200850226),((2,1,0,0),12581575232057),((3,0,0,0),12822493070358)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_1_1 (d f q r : Fin 6) (h : eligible 37 0 1 1 d f q r=true) : ∃ n, good 37 0 1 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_1_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_1_2 : c7Good 0 1 2 [((0,0,0,0),8497962240035),((0,0,0,1),12807978699048),((0,0,0,2),12582547294245),((0,0,1,0),12581473552680),((0,0,1,1),8479138228520),((0,0,2,0),10475527224154),((0,1,0,0),12799926733096),((0,1,0,1),12582547294245),((0,1,1,0),12799926733096),((0,2,0,0),12581308311587),((1,0,0,0),12581305821480),((1,0,0,1),12581305821480),((1,0,1,0),12120794286376),((1,1,0,0),11770745194533),((2,0,0,0),10475527232314)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_1_2 (d f q r : Fin 6) (h : eligible 37 0 1 2 d f q r=true) : ∃ n, good 37 0 1 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_1_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_1_3 : c7Good 0 1 3 [((0,0,0,0),12822494053654),((0,0,0,1),11649087309589),((0,0,1,0),11649481443094),((0,1,0,0),11340487079959),((1,0,0,0),11650018313494)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_1_3 (d f q r : Fin 6) (h : eligible 37 0 1 3 d f q r=true) : ∃ n, good 37 0 1 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_1_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_1_4 : c7Good 0 1 4 [((0,0,0,0),12822494053654)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_1_4 (d f q r : Fin 6) (h : eligible 37 0 1 4 d f q r=true) : ∃ n, good 37 0 1 4 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_1_4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_1 (c d f q r : Fin 6) (h : eligible 37 0 1 c d f q r=true) : ∃ n, good 37 0 1 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_1_0 _ _ _ _ h
  · exact c7Exists_0_1_1 _ _ _ _ h
  · exact c7Exists_0_1_2 _ _ _ _ h
  · exact c7Exists_0_1_3 _ _ _ _ h
  · exact c7Exists_0_1_4 _ _ _ _ h
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_2_0 : c7Good 0 2 0 [((0,0,0,0),12822677620502),((0,0,0,1),10696621438740),((0,0,0,2),12440007120919),((0,0,0,3),9083942566505),((0,0,1,0),10696653014806),((0,0,1,1),12735702542359),((0,0,1,2),9316628188010),((0,0,2,0),12677203257680),((0,0,2,1),9577847487065),((0,0,3,0),12822661826326),((0,1,0,0),10696668808982),((0,1,0,1),12440013387799),((0,1,0,2),10110760942442),((0,1,1,0),12804522653719),((0,1,1,1),10111874893847),((0,1,2,0),9434821716560),((0,2,0,0),12246193707031),((0,2,0,1),12116507720265),((0,2,1,0),9325218130505),((0,3,0,0),9209254738505),((1,0,0,0),9597496611890),((1,0,0,1),12727146162199),((1,0,0,2),12821856520215),((1,0,1,0),12822661826326),((1,0,1,1),9318538832720),((1,0,2,0),9318807267920),((1,1,0,0),12649928151090),((1,1,0,1),11627097667607),((1,1,1,0),9325990029620),((1,2,0,0),10055777167383),((2,0,0,0),12509768743220),((2,0,0,1),9578398513460),((2,0,1,0),9211284191540),((2,1,0,0),9211217099060),((3,0,0,0),12255857383188)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_2_0 (d f q r : Fin 6) (h : eligible 37 0 2 0 d f q r=true) : ∃ n, good 37 0 2 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_2_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_2_1 : c7Good 0 2 1 [((0,0,0,0),10696700344084),((0,0,0,1),12723474925591),((0,0,0,2),9315870264170),((0,0,1,0),12803985782807),((0,0,1,1),10605398767639),((0,0,2,0),12724011796246),((0,1,0,0),12723307194391),((0,1,0,1),12116801370135),((0,1,1,0),12723307194391),((0,2,0,0),9315870272330),((1,0,0,0),12795934738455),((1,0,0,1),12795934738455),((1,0,1,0),12724011796246),((1,1,0,0),12797008480022),((2,0,0,0),12723309553428)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_2_1 (d f q r : Fin 6) (h : eligible 37 0 2 1 d f q r=true) : ∃ n, good 37 0 2 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_2_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_2_2 : c7Good 0 2 2 [((0,0,0,0),12677233854755),((0,0,0,1),9580579211555),((0,0,1,0),11774804244244),((0,1,0,0),9570093464105),((1,0,0,0),11765073483799)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_2_2 (d f q r : Fin 6) (h : eligible 37 0 2 2 d f q r=true) : ∃ n, good 37 0 2 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_2_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_2_3 : c7Good 0 2 3 [((0,0,0,0),12822709155604)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_2_3 (d f q r : Fin 6) (h : eligible 37 0 2 3 d f q r=true) : ∃ n, good 37 0 2 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_2_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_2 (c d f q r : Fin 6) (h : eligible 37 0 2 c d f q r=true) : ∃ n, good 37 0 2 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_2_0 _ _ _ _ h
  · exact c7Exists_0_2_1 _ _ _ _ h
  · exact c7Exists_0_2_2 _ _ _ _ h
  · exact c7Exists_0_2_3 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_3_0 : c7Good 0 3 0 [((0,0,0,0),10478552101970),((0,0,0,1),12310992758807),((0,0,0,2),12117229545495),((0,0,1,0),12750271034450),((0,0,1,1),10478300443730),((0,0,2,0),10478448437840),((0,1,0,0),12117229545495),((0,1,0,1),11211481135127),((0,1,1,0),10476673055570),((0,2,0,0),12310992758807),((1,0,0,0),12750271042610),((1,0,0,1),10478300451890),((1,0,1,0),10490259598160),((1,1,0,0),10475537717810),((2,0,0,0),10311013923380)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_3_0 (d f q r : Fin 6) (h : eligible 37 0 3 0 d f q r=true) : ∃ n, good 37 0 3 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_3_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_3_1 : c7Good 0 3 1 [((0,0,0,0),12750269122085),((0,0,0,1),10477224790565),((0,0,1,0),10476309514790),((0,1,0,0),10478298531365),((1,0,0,0),10309409654570)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_3_1 (d f q r : Fin 6) (h : eligible 37 0 3 1 d f q r=true) : ∃ n, good 37 0 3 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_3_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_3_2 : c7Good 0 3 2 [((0,0,0,0),10478479034915)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_3_2 (d f q r : Fin 6) (h : eligible 37 0 3 2 d f q r=true) : ∃ n, good 37 0 3 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_3_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_3 (c d f q r : Fin 6) (h : eligible 37 0 3 c d f q r=true) : ∃ n, good 37 0 3 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_3_0 _ _ _ _ h
  · exact c7Exists_0_3_1 _ _ _ _ h
  · exact c7Exists_0_3_2 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_4_0 : c7Good 0 4 0 [((0,0,0,0),12822748607570),((0,0,0,1),11650021209170),((0,0,1,0),11651027842130),((0,1,0,0),11650019296805),((1,0,0,0),11651027850290)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_4_0 (d f q r : Fin 6) (h : eligible 37 0 4 0 d f q r=true) : ∃ n, good 37 0 4 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_4_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_4_1 : c7Good 0 4 1 [((0,0,0,0),11651025929765)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_4_1 (d f q r : Fin 6) (h : eligible 37 0 4 1 d f q r=true) : ∃ n, good 37 0 4 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_4_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_4 (c d f q r : Fin 6) (h : eligible 37 0 4 c d f q r=true) : ∃ n, good 37 0 4 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_4_0 _ _ _ _ h
  · exact c7Exists_0_4_1 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_0_5_0 : c7Good 0 5 0 [((0,0,0,0),12822748607570)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_0_5_0 (d f q r : Fin 6) (h : eligible 37 0 5 0 d f q r=true) : ∃ n, good 37 0 5 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_0_5_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_0_5 (c d f q r : Fin 6) (h : eligible 37 0 5 c d f q r=true) : ∃ n, good 37 0 5 c d f q r n := by
  fin_cases c
  · exact c7Exists_0_5_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_0_0 : c7Good 1 0 0 [((0,0,0,0),8498001814851),((0,0,0,1),12821861897988),((0,0,0,2),8497947428961),((0,0,0,3),12382477384040),((0,0,0,4),12822742647075),((0,0,1,0),12822113494787),((0,0,1,1),8497678993761),((0,0,1,2),12807719892050),((0,0,1,3),12821575252050),((0,0,2,0),8497963219026),((0,0,2,1),12734704534369),((0,0,2,2),10049019804256),((0,0,3,0),12318068603224),((0,0,3,1),11648797526881),((0,0,4,0),12822742708756),((0,1,0,0),12822693422853),((0,1,0,1),8497750156611),((0,1,0,2),12661870852713),((0,1,0,3),12822742638915),((0,1,1,0),8497947437121),((0,1,1,1),12807718582610),((0,1,1,2),10049019804256),((0,1,2,0),12661684333145),((0,1,2,1),11648542800736),((0,1,3,0),12820597139521),((0,2,0,0),8497947437121),((0,2,0,1),12807978690888),((0,2,0,2),12576508979265),((0,2,1,0),12803417270600),((0,2,1,1),11478759450691),((0,2,2,0),12578254301251),((0,3,0,0),12822492095237),((0,3,0,1),11211369748487),((0,3,1,0),11649590568707),((0,4,0,0),12822492095237),((1,0,0,0),12822677624582),((1,0,0,1),8497963227186),((1,0,0,2),12657390344809),((1,0,0,3),12820596152370),((1,0,1,0),8497749169716),((1,0,1,1),12734704077409),((1,0,1,2),12816521263440),((1,0,2,0),12657828592217),((1,0,2,1),12183349131600),((1,0,3,0),12822742700596),((1,1,0,0),9597441419013),((1,1,0,1),12731662509830),((1,1,0,2),8332642507626),((1,1,1,0),12658900838149),((1,1,1,1),8332642511706),((1,1,2,0),8259914263386),((1,2,0,0),12576610134601),((1,2,0,1),9578163284553),((1,2,1,0),8474341902921),((1,3,0,0),12821418354437),((2,0,0,0),8497963227186),((2,0,0,1),12807711250744),((2,0,0,2),12578253314100),((2,0,1,0),12803952220472),((2,0,1,1),12578253314100),((2,0,2,0),12576761686066),((2,1,0,0),12576911137080),((2,1,0,1),8478887553336),((2,1,1,0),11773160069432),((2,2,0,0),10475794672458),((3,0,0,0),12822493074438),((3,0,0,1),11649338971908),((3,0,1,0),11276062631943),((3,1,0,0),11649212028678),((4,0,0,0),12822493074438)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_0_0 (d f q r : Fin 6) (h : eligible 37 1 0 0 d f q r=true) : ∃ n, good 37 1 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_0_1 : c7Good 1 0 1 [((0,0,0,0),12822362794051),((0,0,0,1),10696733835555),((0,0,0,2),12653314472553),((0,0,0,3),12822742647075),((0,0,1,0),10696353990691),((0,0,1,1),12654470276870),((0,0,1,2),8339620842081),((0,0,2,0),12383069170265),((0,0,2,1),8478604298841),((0,0,3,0),8113785375321),((0,1,0,0),8116301441061),((0,1,0,1),12807978699048),((0,1,0,2),12822646032165),((0,1,1,0),12654493308678),((0,1,1,1),8407803456321),((0,1,2,0),8114426493786),((0,2,0,0),12612794542401),((0,2,0,1),11648545872737),((0,2,1,0),8476791368001),((0,3,0,0),12818651092742),((1,0,0,0),10696484262918),((1,0,0,1),12576761743666),((1,0,0,2),10454291217258),((1,0,1,0),12577180588067),((1,0,1,1),8405934020916),((1,0,2,0),9428550056794),((1,1,0,0),12653937322561),((1,1,0,1),10677674920488),((1,1,1,0),10455487878918),((1,2,0,0),12812256909347),((2,0,0,0),12576760171065),((2,0,0,1),12576760171065),((2,0,1,0),9576284297524),((2,1,0,0),12189243169337),((3,0,0,0),12822493074438)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_0_1 (d f q r : Fin 6) (h : eligible 37 1 0 1 d f q r=true) : ∃ n, good 37 1 0 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_0_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_0_2 : c7Good 1 0 2 [((0,0,0,0),10696485246214),((0,0,0,1),12577180567848),((0,0,0,2),12577027631400),((0,0,1,0),12723211932678),((0,0,1,1),11478759458851),((0,0,2,0),8114724383016),((0,1,0,0),12513827846181),((0,1,0,1),10489446143749),((0,1,1,0),8115781351461),((0,2,0,0),12191650916387),((1,0,0,0),12577027631400),((1,0,0,1),11477685717288),((1,0,1,0),12577296066856),((1,1,0,0),12191650916387),((2,0,0,0),12812256889128)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_0_2 (d f q r : Fin 6) (h : eligible 37 1 0 2 d f q r=true) : ∃ n, good 37 1 0 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_0_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_0_3 : c7Good 1 0 3 [((0,0,0,0),12822494057734),((0,0,0,1),11218881370219),((0,0,1,0),11649087248134),((0,1,0,0),11662468024069),((1,0,0,0),11650018317574)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_0_3 (d f q r : Fin 6) (h : eligible 37 1 0 3 d f q r=true) : ∃ n, good 37 1 0 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_0_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_0_4 : c7Good 1 0 4 [((0,0,0,0),12822494057734)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_0_4 (d f q r : Fin 6) (h : eligible 37 1 0 4 d f q r=true) : ∃ n, good 37 1 0 4 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_0_4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_1_0 (c d f q r : Fin 6) (h : eligible 37 1 0 c d f q r=true) : ∃ n, good 37 1 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_1_0_0 _ _ _ _ h
  · exact c7Exists_1_0_1 _ _ _ _ h
  · exact c7Exists_1_0_2 _ _ _ _ h
  · exact c7Exists_1_0_3 _ _ _ _ h
  · exact c7Exists_1_0_4 _ _ _ _ h
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_1_0 : c7Good 1 1 0 [((0,0,0,0),12822361806900),((0,0,0,1),10696353003540),((0,0,0,2),12318376221289),((0,0,0,3),8049108159081),((0,0,1,0),10696733897236),((0,0,1,1),12650461501189),((0,0,1,2),8337123019626),((0,0,2,0),12649272212057),((0,0,2,1),8481085339986),((0,0,3,0),12822742708756),((0,1,0,0),10696483283717),((0,1,0,1),12577448040468),((0,1,0,2),9432592317290),((0,1,1,0),12576509036865),((0,1,1,1),8478678919491),((0,1,2,0),10450248956762),((0,2,0,0),12576509495881),((0,2,0,1),9580579203395),((0,2,1,0),12576509495881),((0,3,0,0),12822492095237),((1,0,0,0),8051875948566),((1,0,0,1),12650466715397),((1,0,0,2),8049733487466),((1,0,1,0),12803952228632),((1,0,1,1),8480816912946),((1,0,2,0),12822661826326),((1,1,0,0),12649927563570),((1,1,0,1),11550971864837),((1,1,1,0),11773160077592),((1,2,0,0),10054644362058),((2,0,0,0),12612810332466),((2,0,0,1),8481085348146),((2,0,1,0),11648294218578),((2,1,0,0),11644277536788),((3,0,0,0),12818666891013)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_1_0 (d f q r : Fin 6) (h : eligible 37 1 1 0 d f q r=true) : ∃ n, good 37 1 1 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_1_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_1_1 : c7Good 1 1 1 [((0,0,0,0),9086962083590),((0,0,0,1),12577452210196),((0,0,0,2),9084551060330),((0,0,1,0),12577182664995),((0,0,1,1),11477957359636),((0,0,2,0),10119352970074),((0,1,0,0),12799943518471),((0,1,0,1),9580310776355),((0,1,1,0),12799943518471),((0,2,0,0),12822409189382),((1,0,0,0),12795934742535),((1,0,0,1),12795934742535),((1,0,1,0),10675259062804),((1,1,0,0),11770225109253),((2,0,0,0),12818130020613)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_1_1 (d f q r : Fin 6) (h : eligible 37 1 1 1 d f q r=true) : ∃ n, good 37 1 1 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_1_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_1_2 : c7Good 1 1 2 [((0,0,0,0),12677233854755),((0,0,0,1),9580579211555),((0,0,1,0),11648825210629),((0,1,0,0),11643748707139),((1,0,0,0),11645888117524)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_1_2 (d f q r : Fin 6) (h : eligible 37 1 1 2 d f q r=true) : ∃ n, good 37 1 1 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_1_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_1_3 : c7Good 1 1 3 [((0,0,0,0),12814387656724)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_1_3 (d f q r : Fin 6) (h : eligible 37 1 1 3 d f q r=true) : ∃ n, good 37 1 1 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_1_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_1_1 (c d f q r : Fin 6) (h : eligible 37 1 1 c d f q r=true) : ∃ n, good 37 1 1 c d f q r n := by
  fin_cases c
  · exact c7Exists_1_1_0 _ _ _ _ h
  · exact c7Exists_1_1_1 _ _ _ _ h
  · exact c7Exists_1_1_2 _ _ _ _ h
  · exact c7Exists_1_1_3 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_2_0 : c7Good 1 2 0 [((0,0,0,0),10696486233605),((0,0,0,1),12719185404677),((0,0,0,2),8050567325976),((0,0,1,0),12577448016152),((0,0,1,1),12578253322260),((0,0,2,0),12577311861016),((0,1,0,0),12577311861016),((0,1,0,1),12577043425560),((0,1,1,0),11477953165592),((0,2,0,0),12812508608792),((1,0,0,0),12449402353686),((1,0,0,1),8051355858966),((1,0,1,0),10489194424070),((1,1,0,0),11156563867668),((2,0,0,0),12256075491348)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_2_0 (d f q r : Fin 6) (h : eligible 37 1 2 0 d f q r=true) : ∃ n, good 37 1 2 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_2_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_2_1 : c7Good 1 2 1 [((0,0,0,0),12814387656724),((0,0,0,1),10489436681990),((0,0,1,0),11775039125524),((0,1,0,0),10478210599715),((1,0,0,0),10475536538420)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_2_1 (d f q r : Fin 6) (h : eligible 37 1 2 1 d f q r=true) : ∃ n, good 37 1 2 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_2_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_2_2 : c7Good 1 2 2 [((0,0,0,0),10478479034915)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_2_2 (d f q r : Fin 6) (h : eligible 37 1 2 2 d f q r=true) : ∃ n, good 37 1 2 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_2_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_1_2 (c d f q r : Fin 6) (h : eligible 37 1 2 c d f q r=true) : ∃ n, good 37 1 2 c d f q r n := by
  fin_cases c
  · exact c7Exists_1_2_0 _ _ _ _ h
  · exact c7Exists_1_2_1 _ _ _ _ h
  · exact c7Exists_1_2_2 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_3_0 : c7Good 1 3 0 [((0,0,0,0),12822495045125),((0,0,0,1),11648835659525),((0,0,1,0),11283574319195),((0,1,0,0),11650019304965),((1,0,0,0),11662215382790)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_3_0 (d f q r : Fin 6) (h : eligible 37 1 3 0 d f q r=true) : ∃ n, good 37 1 3 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_3_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_3_1 : c7Good 1 3 1 [((0,0,0,0),11645904833315)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_3_1 (d f q r : Fin 6) (h : eligible 37 1 3 1 d f q r=true) : ∃ n, good 37 1 3 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_3_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_1_3 (c d f q r : Fin 6) (h : eligible 37 1 3 c d f q r=true) : ∃ n, good 37 1 3 c d f q r n := by
  fin_cases c
  · exact c7Exists_1_3_0 _ _ _ _ h
  · exact c7Exists_1_3_1 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_1_4_0 : c7Good 1 4 0 [((0,0,0,0),12822495045125)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_1_4_0 (d f q r : Fin 6) (h : eligible 37 1 4 0 d f q r=true) : ∃ n, good 37 1 4 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_1_4_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_1_4 (c d f q r : Fin 6) (h : eligible 37 1 4 c d f q r=true) : ∃ n, good 37 1 4 c d f q r n := by
  fin_cases c
  · exact c7Exists_1_4_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_0_0 : c7Good 2 0 0 [((0,0,0,0),12822661830406),((0,0,0,1),10696637228805),((0,0,0,2),12375581628423),((0,0,0,3),9148619782761),((0,0,1,0),10696653018886),((0,0,1,1),12375588939783),((0,0,1,2),10046067014506),((0,0,2,0),12310887700487),((0,0,2,1),12180664777305),((0,0,3,0),9213296999001),((0,1,0,0),10696668813062),((0,1,0,1),12731660281863),((0,1,0,2),9316375550826),((0,1,1,0),12731794466823),((0,1,1,1),11146676803591),((0,1,2,0),9316375554906),((0,2,0,0),12677219051841),((0,2,0,1),9578131716681),((0,2,1,0),9576286218561),((0,3,0,0),12822677624582),((1,0,0,0),10696684611333),((1,0,0,1),12727768913927),((1,0,0,2),9316122909546),((1,0,1,0),12727617955847),((1,0,1,1),12181494376455),((1,0,2,0),9316122913626),((1,1,0,0),12799960295431),((1,1,0,1),10601356507143),((1,1,1,0),11628106332167),((1,2,0,0),12728305784582),((2,0,0,0),12677234841906),((2,0,0,1),9580580198706),((2,0,1,0),9574120979001),((2,1,0,0),11770510321413),((3,0,0,0),12822693422853)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_0_0 (d f q r : Fin 6) (h : eligible 37 2 0 0 d f q r=true) : ∃ n, good 37 2 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_0_1 : c7Good 2 0 1 [((0,0,0,0),9597496673571),((0,0,0,1),12723103901703),((0,0,0,2),12821603883015),((0,0,1,0),12645901615395),((0,0,1,1),11623055407111),((0,0,2,0),10120471160839),((0,1,0,0),12822677624582),((0,1,0,1),9318554626881),((0,1,1,0),9321710860581),((0,2,0,0),9318823062081),((1,0,0,0),12723206494215),((1,0,0,1),12723206494215),((1,0,1,0),12724011800326),((1,1,0,0),12797008484102),((2,0,0,0),12723103901703)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_0_1 (d f q r : Fin 6) (h : eligible 37 2 0 1 d f q r=true) : ∃ n, good 37 2 0 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_0_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_0_2 : c7Good 2 0 2 [((0,0,0,0),12514062727461),((0,0,0,1),9578651220261),((0,0,1,0),9215511083301),((0,1,0,0),9215578175781),((1,0,0,0),11765547570949)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_0_2 (d f q r : Fin 6) (h : eligible 37 2 0 2 d f q r=true) : ∃ n, good 37 2 0 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_0_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_0_3 : c7Good 2 0 3 [((0,0,0,0),12320282941189)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_0_3 (d f q r : Fin 6) (h : eligible 37 2 0 3 d f q r=true) : ∃ n, good 37 2 0 3 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_0_3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_2_0 (c d f q r : Fin 6) (h : eligible 37 2 0 c d f q r=true) : ∃ n, good 37 2 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_2_0_0 _ _ _ _ h
  · exact c7Exists_2_0_1 _ _ _ _ h
  · exact c7Exists_2_0_2 _ _ _ _ h
  · exact c7Exists_2_0_3 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_1_0 : c7Good 2 1 0 [((0,0,0,0),9597495686676),((0,0,0,1),12646170046996),((0,0,0,2),10185165088775),((0,0,1,0),12719061575687),((0,0,1,1),12718524704775),((0,0,2,0),12821351245831),((0,1,0,0),12719180949511),((0,1,0,1),12719717820165),((0,1,1,0),12719180949511),((0,2,0,0),12719061575687),((1,0,0,0),12822693422853),((1,0,0,1),9321458219286),((1,0,1,0),9318570416946),((1,1,0,0),11770510321413),((2,0,0,0),9318838852146)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_1_0 (d f q r : Fin 6) (h : eligible 37 2 1 0 d f q r=true) : ∃ n, good 37 2 1 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_1_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_1_1 : c7Good 2 1 1 [((0,0,0,0),12384708433670),((0,0,0,1),10185685186310),((0,0,1,0),11220754544389),((0,1,0,0),9320711600406),((1,0,0,0),9316164913701)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_1_1 (d f q r : Fin 6) (h : eligible 37 2 1 1 d f q r=true) : ∃ n, good 37 2 1 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_1_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_1_2 : c7Good 2 1 2 [((0,0,0,0),12320266168069)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_1_2 (d f q r : Fin 6) (h : eligible 37 2 1 2 d f q r=true) : ∃ n, good 37 2 1 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_1_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_2_1 (c d f q r : Fin 6) (h : eligible 37 2 1 c d f q r=true) : ∃ n, good 37 2 1 c d f q r n := by
  fin_cases c
  · exact c7Exists_2_1_0 _ _ _ _ h
  · exact c7Exists_2_1_1 _ _ _ _ h
  · exact c7Exists_2_1_2 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_2_0 : c7Good 2 2 0 [((0,0,0,0),12449637234966),((0,0,0,1),9151085590806),((0,0,1,0),9574608959766),((0,1,0,0),11769589831430),((1,0,0,0),9151152683286)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_2_0 (d f q r : Fin 6) (h : eligible 37 2 2 0 d f q r=true) : ∃ n, good 37 2 2 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_2_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_2_1 : c7Good 2 2 1 [((0,0,0,0),11285213583110)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_2_1 (d f q r : Fin 6) (h : eligible 37 2 2 1 d f q r=true) : ∃ n, good 37 2 2 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_2_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_2_2 (c d f q r : Fin 6) (h : eligible 37 2 2 c d f q r=true) : ∃ n, good 37 2 2 c d f q r n := by
  fin_cases c
  · exact c7Exists_2_2_0 _ _ _ _ h
  · exact c7Exists_2_2_1 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_2_3_0 : c7Good 2 3 0 [((0,0,0,0),12384708433670)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_2_3_0 (d f q r : Fin 6) (h : eligible 37 2 3 0 d f q r=true) : ∃ n, good 37 2 3 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_2_3_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_2_3 (c d f q r : Fin 6) (h : eligible 37 2 3 c d f q r=true) : ∃ n, good 37 2 3 c d f q r n := by
  fin_cases c
  · exact c7Exists_2_3_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_0_0 : c7Good 3 0 0 [((0,0,0,0),10478552163651),((0,0,0,1),12246583977991),((0,0,0,2),12181906761735),((0,0,1,0),12181906761735),((0,0,1,1),11147072354311),((0,0,2,0),12246583977991),((0,1,0,0),12750271096131),((0,1,0,1),10478300505411),((0,1,1,0),10476958329411),((0,2,0,0),10478464232001),((1,0,0,0),12750270109236),((1,0,0,1),10477225777716),((1,0,1,0),10478299518516),((1,1,0,0),10476057795126),((2,0,0,0),10478480022066)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_0_0 (d f q r : Fin 6) (h : eligible 37 3 0 0 d f q r=true) : ∃ n, good 37 3 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_0_1 : c7Good 3 0 1 [((0,0,0,0),12750271104291),((0,0,0,1),10478300513571),((0,0,1,0),10475806214691),((0,1,0,0),10490275392321),((1,0,0,0),10313435076411)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_0_1 (d f q r : Fin 6) (h : eligible 37 3 0 1 d f q r=true) : ∃ n, good 37 3 0 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_0_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_0_2 : c7Good 3 0 2 [((0,0,0,0),10315307907621)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_0_2 (d f q r : Fin 6) (h : eligible 37 3 0 2 d f q r=true) : ∃ n, good 37 3 0 2 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_0_2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_3_0 (c d f q r : Fin 6) (h : eligible 37 3 0 c d f q r=true) : ∃ n, good 37 3 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_3_0_0 _ _ _ _ h
  · exact c7Exists_3_0_1 _ _ _ _ h
  · exact c7Exists_3_0_2 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_1_0 : c7Good 3 1 0 [((0,0,0,0),12750270117396),((0,0,0,1),10476057934356),((0,0,1,0),10478299526676),((0,1,0,0),10248742070091),((1,0,0,0),10490291182386)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_1_0 (d f q r : Fin 6) (h : eligible 37 3 1 0 d f q r=true) : ∃ n, good 37 3 1 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_1_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_1_1 : c7Good 3 1 1 [((0,0,0,0),10493731633686)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_1_1 (d f q r : Fin 6) (h : eligible 37 3 1 1 d f q r=true) : ∃ n, good 37 3 1 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_1_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_3_1 (c d f q r : Fin 6) (h : eligible 37 3 1 c d f q r=true) : ∃ n, good 37 3 1 c d f q r n := by
  fin_cases c
  · exact c7Exists_3_1_0 _ _ _ _ h
  · exact c7Exists_3_1_1 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_3_2_0 : c7Good 3 2 0 [((0,0,0,0),10250882415126)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_3_2_0 (d f q r : Fin 6) (h : eligible 37 3 2 0 d f q r=true) : ∃ n, good 37 3 2 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_3_2_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_3_2 (c d f q r : Fin 6) (h : eligible 37 3 2 c d f q r=true) : ∃ n, good 37 3 2 c d f q r n := by
  fin_cases c
  · exact c7Exists_3_2_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_4_0_0 : c7Good 4 0 0 [((0,0,0,0),12822748669251),((0,0,0,1),11650021270851),((0,0,1,0),11650020283956),((0,1,0,0),11651027903811),((1,0,0,0),11651026916916)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_4_0_0 (d f q r : Fin 6) (h : eligible 37 4 0 0 d f q r=true) : ∃ n, good 37 4 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_4_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_4_0_1 : c7Good 4 0 1 [((0,0,0,0),11651027911971)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_4_0_1 (d f q r : Fin 6) (h : eligible 37 4 0 1 d f q r=true) : ∃ n, good 37 4 0 1 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_4_0_1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_4_0 (c d f q r : Fin 6) (h : eligible 37 4 0 c d f q r=true) : ∃ n, good 37 4 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_4_0_0 _ _ _ _ h
  · exact c7Exists_4_0_1 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_4_1_0 : c7Good 4 1 0 [((0,0,0,0),11651026925076)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_4_1_0 (d f q r : Fin 6) (h : eligible 37 4 1 0 d f q r=true) : ∃ n, good 37 4 1 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_4_1_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_4_1 (c d f q r : Fin 6) (h : eligible 37 4 1 c d f q r=true) : ∃ n, good 37 4 1 c d f q r n := by
  fin_cases c
  · exact c7Exists_4_1_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Check_5_0_0 : c7Good 5 0 0 [((0,0,0,0),12822748669251)] := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Exists_5_0_0 (d f q r : Fin 6) (h : eligible 37 5 0 0 d f q r=true) : ∃ n, good 37 5 0 0 d f q r n := c7_complete _ _ _ _ _ _ _ h _ c7Check_5_0_0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem c7Prefix_5_0 (c d f q r : Fin 6) (h : eligible 37 5 0 c d f q r=true) : ∃ n, good 37 5 0 c d f q r n := by
  fin_cases c
  · exact c7Exists_5_0_0 _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem complete_c7 (a b c d f q r : Fin 6) (h : eligible 37 a b c d f q r=true) : ∃ n, good 37 a b c d f q r n := by
  fin_cases a <;> fin_cases b
  · exact c7Prefix_0_0 _ _ _ _ _ h
  · exact c7Prefix_0_1 _ _ _ _ _ h
  · exact c7Prefix_0_2 _ _ _ _ _ h
  · exact c7Prefix_0_3 _ _ _ _ _ h
  · exact c7Prefix_0_4 _ _ _ _ _ h
  · exact c7Prefix_0_5 _ _ _ _ _ h
  · exact c7Prefix_1_0 _ _ _ _ _ h
  · exact c7Prefix_1_1 _ _ _ _ _ h
  · exact c7Prefix_1_2 _ _ _ _ _ h
  · exact c7Prefix_1_3 _ _ _ _ _ h
  · exact c7Prefix_1_4 _ _ _ _ _ h
  · simp [eligible] at h <;> omega
  · exact c7Prefix_2_0 _ _ _ _ _ h
  · exact c7Prefix_2_1 _ _ _ _ _ h
  · exact c7Prefix_2_2 _ _ _ _ _ h
  · exact c7Prefix_2_3 _ _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · exact c7Prefix_3_0 _ _ _ _ _ h
  · exact c7Prefix_3_1 _ _ _ _ _ h
  · exact c7Prefix_3_2 _ _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · exact c7Prefix_4_0 _ _ _ _ _ h
  · exact c7Prefix_4_1 _ _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · exact c7Prefix_5_0 _ _ _ _ _ h
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
  · simp [eligible] at h <;> omega
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem complete (e : Fin 38) (a b c d f q r : Fin 6) (h : eligible e a b c d f q r=true) : ∃ n, good e a b c d f q r n := by
  fin_cases e
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck0 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck1 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck2 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck3 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck4 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck5 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck6 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck7 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck8 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck9 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck10 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck11 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck12 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck13 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck14 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck15 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck16 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck17 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck18 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck19 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck20 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck21 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck22 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck23 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck24 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck25 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck26 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck27 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck28 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck29 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck30 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck31 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck32 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck33 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck34 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck35 a)
  · exact list_complete _ _ _ _ _ _ _ _ h _ (listCheck36 a)
  · exact complete_c7 _ _ _ _ _ _ _ h
end BSeven
open Finset SimpleGraph
open scoped Classical
namespace BSevenPartition
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem partition (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (x : Fin 7 ↪ Fin 21)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 7 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5∪L 6)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5∪L 6, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 7 => U.filter (C.Adj (x i))
  let R := U\(L 0∪L 1∪L 2∪L 3∪L 4∪L 5∪L 6)
  have hU (w : Fin 21) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
    refine ⟨(mem_sdiff.mp hw).1,?_⟩
    intro i h
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hL (i : Fin 7) (w : Fin 21) (hw : w∈L i) :
      w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
  change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4∪L 5∪L 6, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hw := hU w (hL i w hwi).1
    exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
      (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
  · intro w hw v hv hadj
    have hex : ∃ i : Fin 7, w∈L i := by
      simp only [mem_union] at hw
      rcases hw with ((((((h|h)|h)|h)|h)|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
      · exact ⟨6,h⟩
    obtain ⟨i,hi⟩:=hex
    have hh := hU w (hL i w hi).1
    exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
      (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
  · intro w hw i hadj
    have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
    apply (mem_sdiff.mp hw).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hh))))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh))))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hh))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hh)))
    · exact mem_union_left _ (mem_union_right _ (hh))
    · exact mem_union_right _ (hh)
  · intro w y z hw hy hz hwy hwz
    have hh := hU w (mem_sdiff.mp hw).1
    exact no_branch C T w y z (hn w hh.1 hh.2)
      (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz

end BSevenPartition
open Finset SimpleGraph
open scoped Classical
namespace BSeven
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem indexed (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
    (x : Fin 7 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 38) (hc : ∀ i j : Fin 7, core e i j=true ↔ C.Adj (x i) (x j)) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 7 => U.filter (C.Adj (x i))
    ∃ a b c d f q r : Fin 6, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧ q.val=(L 5).card ∧ r.val=(L 6).card ∧
        eligible e a b c d f q r=true ∧
        ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q r i j=true := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 7 => U.filter (C.Adj (x i))
  let V := L 0∪L 1∪L 2∪L 3∪L 4∪L 5∪L 6
  let R := U\V
  obtain ⟨hdis,hleaf,hres,hm⟩ := BSevenPartition.partition C T x (fun i=>(hx i).1) hn
  change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
  change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
  change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
  change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
  have hB : B.card=7 := by simp [B,card_image_of_injective _ x.injective]
  have hBT : B⊆T := by
    intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    exact (hx i).1
  have hU : U.card=5 := by rw [card_sdiff_of_subset hBT,hB,hT]
  have hLU (i : Fin 7) : L i⊆U := filter_subset _ _
  have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)) (hLU 5)) (hLU 6)
  have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card+(L 6).card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 6 (by decide),hdis 1 6 (by decide)⟩,hdis 2 6 (by decide)⟩,hdis 3 6 (by decide)⟩,hdis 4 6 (by decide)⟩,hdis 5 6 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 5 (by decide),hdis 1 5 (by decide)⟩,hdis 2 5 (by decide)⟩,hdis 3 5 (by decide)⟩,hdis 4 5 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
      card_union_of_disjoint (hdis 0 1 (by decide))]
  have hR : R.card=5-V.card := by rw [card_sdiff_of_subset hVU,hU]
  have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card+(L 5).card+(L 6).card ≤ 5 := by
    have h:=card_le_card hVU
    omega
  let a : Fin 6 := ⟨(L 0).card,by omega⟩
  let b : Fin 6 := ⟨(L 1).card,by omega⟩
  let c : Fin 6 := ⟨(L 2).card,by omega⟩
  let d : Fin 6 := ⟨(L 3).card,by omega⟩
  let f : Fin 6 := ⟨(L 4).card,by omega⟩
  let q : Fin 6 := ⟨(L 5).card,by omega⟩
  let r : Fin 6 := ⟨(L 6).card,by omega⟩
  have hdeg (i : Fin 7) :
      2 ≤ (L i).card+((univ : Finset (Fin 7)).filter (fun j=>core e i j=true)).card := by
    let D := (univ : Finset (Fin 7)).filter (fun j=>core e i j=true)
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
  have hcard : ∀ (e : Fin 38) (i : Fin 7) (n : Fin 6),
      2≤n.val+((univ : Finset (Fin 7)).filter (fun j=>core e i j=true)).card →
      need e i≤n.val := by decide
  have hel : eligible e a b c d f q r=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hsum,hcard e 0 a (hdeg 0)⟩,hcard e 1 b (hdeg 1)⟩,hcard e 2 c (hdeg 2)⟩,hcard e 3 d (hdeg 3)⟩,hcard e 4 f (hdeg 4)⟩,hcard e 5 q (hdeg 5)⟩,hcard e 6 r (hdeg 6)⟩
  obtain ⟨rr,hrn,hr,hord⟩:=ExteriorMatchingSimple.pair_order C R hm
  have hrl : rr.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
  have hrmem (u : Fin 21) : u∈rr ↔ u∈R := by rw [←hr,List.mem_toFinset]
  have hbmem (u : Fin 21) : u∈B ↔ ∃ i : Fin 7, x i=u := by simp [B]
  have hUB (u : Fin 21) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
  have hLR (i : Fin 7) (u : Fin 21) (hu : u∈L i) : u∉R := by
    intro h
    apply (mem_sdiff.mp h).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (hu))))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu))))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (hu))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hu)))
    · exact mem_union_left _ (mem_union_right _ (hu))
    · exact mem_union_right _ (hu)
  let p := [x 0,x 1,x 2,x 3,x 4,x 5,x 6]
  let p0 := p++(L 0).toList
  let p1 := p0++(L 1).toList
  let p2 := p1++(L 2).toList
  let p3 := p2++(L 3).toList
  let p4 := p3++(L 4).toList
  let p5 := p4++(L 5).toList
  let p6 := p5++(L 6).toList
  let l := p6++rr
  have hp : p.length=7 := rfl
  have hp0 : p0.length=7+a.val := by simp [p0,hp,a]
  have hp1 : p1.length=7+a.val+b.val := by simp [p1,hp0,b]
  have hp2 : p2.length=7+a.val+b.val+c.val := by simp [p2,hp1,c]
  have hp3 : p3.length=7+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
  have hp4 : p4.length=7+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
  have hp5 : p5.length=7+a.val+b.val+c.val+d.val+f.val+q.val := by simp [p5,hp4,q]
  have hp6 : p6.length=7+a.val+b.val+c.val+d.val+f.val+q.val+r.val := by simp [p6,hp5,r]
  have hl : l.length=12 := by
    simp only [l,List.length_append,hp6,hrl,hR,hV,a,b,c,d,f,q,r]
    omega
  have hpn : p.Nodup := by
    simp [p,x.injective.ne (show (0:Fin 7)≠1 by decide),x.injective.ne (show (0:Fin 7)≠2 by decide),x.injective.ne (show (1:Fin 7)≠2 by decide),x.injective.ne (show (0:Fin 7)≠3 by decide),x.injective.ne (show (1:Fin 7)≠3 by decide),x.injective.ne (show (2:Fin 7)≠3 by decide),x.injective.ne (show (0:Fin 7)≠4 by decide),x.injective.ne (show (1:Fin 7)≠4 by decide),x.injective.ne (show (2:Fin 7)≠4 by decide),x.injective.ne (show (3:Fin 7)≠4 by decide),x.injective.ne (show (0:Fin 7)≠5 by decide),x.injective.ne (show (1:Fin 7)≠5 by decide),x.injective.ne (show (2:Fin 7)≠5 by decide),x.injective.ne (show (3:Fin 7)≠5 by decide),x.injective.ne (show (4:Fin 7)≠5 by decide),x.injective.ne (show (0:Fin 7)≠6 by decide),x.injective.ne (show (1:Fin 7)≠6 by decide),x.injective.ne (show (2:Fin 7)≠6 by decide),x.injective.ne (show (3:Fin 7)≠6 by decide),x.injective.ne (show (4:Fin 7)≠6 by decide),x.injective.ne (show (5:Fin 7)≠6 by decide)]
  have hpmem (u : Fin 21) (hu : u∈p) : u∈B := by
    simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have pL (i : Fin 7) (u : Fin 21) (hu : u∈p) (v : Fin 21) (hv : v∈(L i).toList) : u≠v := by
    intro h
    exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
  have LL (i j : Fin 7) (hne : i≠j) (u : Fin 21) (hu : u∈(L i).toList)
      (v : Fin 21) (hv : v∈(L j).toList) : u≠v := by
    intro h
    exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
  have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
  have hp1n : p1.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp0n,(L 1).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p0,List.mem_append] at hu
    rcases hu with h|h
    · exact pL 1 u h v hv
    · exact LL 0 1 (by decide) u h v hv
  have hp2n : p2.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp1n,(L 2).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p1,p0,List.mem_append] at hu
    rcases hu with (h|h)|h
    · exact pL 2 u h v hv
    · exact LL 0 2 (by decide) u h v hv
    · exact LL 1 2 (by decide) u h v hv
  have hp3n : p3.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp2n,(L 3).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p2,p1,p0,List.mem_append] at hu
    rcases hu with ((h|h)|h)|h
    · exact pL 3 u h v hv
    · exact LL 0 3 (by decide) u h v hv
    · exact LL 1 3 (by decide) u h v hv
    · exact LL 2 3 (by decide) u h v hv
  have hp4n : p4.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp3n,(L 4).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p3,p2,p1,p0,List.mem_append] at hu
    rcases hu with (((h|h)|h)|h)|h
    · exact pL 4 u h v hv
    · exact LL 0 4 (by decide) u h v hv
    · exact LL 1 4 (by decide) u h v hv
    · exact LL 2 4 (by decide) u h v hv
    · exact LL 3 4 (by decide) u h v hv
  have hp5n : p5.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp4n,(L 5).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p4,p3,p2,p1,p0,List.mem_append] at hu
    rcases hu with ((((h|h)|h)|h)|h)|h
    · exact pL 5 u h v hv
    · exact LL 0 5 (by decide) u h v hv
    · exact LL 1 5 (by decide) u h v hv
    · exact LL 2 5 (by decide) u h v hv
    · exact LL 3 5 (by decide) u h v hv
    · exact LL 4 5 (by decide) u h v hv
  have hp6n : p6.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp5n,(L 6).nodup_toList,?_⟩
    intro u hu v hv
    simp only [p5,p4,p3,p2,p1,p0,List.mem_append] at hu
    rcases hu with (((((h|h)|h)|h)|h)|h)|h
    · exact pL 6 u h v hv
    · exact LL 0 6 (by decide) u h v hv
    · exact LL 1 6 (by decide) u h v hv
    · exact LL 2 6 (by decide) u h v hv
    · exact LL 3 6 (by decide) u h v hv
    · exact LL 4 6 (by decide) u h v hv
    · exact LL 5 6 (by decide) u h v hv
  have hln : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp6n,hrn,?_⟩
    intro u hu v hv he
    have hvr: v∈R := (hrmem v).mp hv
    subst v
    simp only [p6,p5,p4,p3,p2,p1,p0,List.mem_append] at hu
    rcases hu with ((((((h|h)|h)|h)|h)|h)|h)|h
    · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
    · exact hLR 0 u (mem_toList.mp h) hvr
    · exact hLR 1 u (mem_toList.mp h) hvr
    · exact hLR 2 u (mem_toList.mp h) hvr
    · exact hLR 3 u (mem_toList.mp h) hvr
    · exact hLR 4 u (mem_toList.mp h) hvr
    · exact hLR 5 u (mem_toList.mp h) hvr
    · exact hLR 6 u (mem_toList.mp h) hvr
  let g : Fin 12 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
  have g0 (i : Fin 12) (hi : i.val < 7) : g i=x ⟨i.val,hi⟩ := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_left (show i.val < p.length by omega)]
    interval_cases hv : i.val <;> simp [p,hv]
  have gL0 (i : Fin 12) (h0 : 7 ≤ i.val) (h1 : i.val < 7+a.val) : g i∈L 0 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_right (show p.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL1 (i : Fin 12) (h0 : 7+a.val ≤ i.val) (h1 : i.val < 7+a.val+b.val) : g i∈L 1 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_right (show p0.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL2 (i : Fin 12) (h0 : 7+a.val+b.val ≤ i.val) (h1 : i.val < 7+a.val+b.val+c.val) : g i∈L 2 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_right (show p1.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL3 (i : Fin 12) (h0 : 7+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 7+a.val+b.val+c.val+d.val) : g i∈L 3 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_right (show p2.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL4 (i : Fin 12) (h0 : 7+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 7+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_right (show p3.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL5 (i : Fin 12) (h0 : 7+a.val+b.val+c.val+d.val+f.val ≤ i.val) (h1 : i.val < 7+a.val+b.val+c.val+d.val+f.val+q.val) : g i∈L 5 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_left (show i.val < p5.length by omega),
      List.getElem_append_right (show p4.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL6 (i : Fin 12) (h0 : 7+a.val+b.val+c.val+d.val+f.val+q.val ≤ i.val) (h1 : i.val < 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val) : g i∈L 6 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p6.length by omega),
      List.getElem_append_right (show p5.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have hsuml : l.length=p6.length+rr.length := List.length_append
  have hrl' : rr.length=12-(7+a.val+b.val+c.val+d.val+f.val+q.val+r.val) := by omega
  have gR (i : Fin 12) (h0 : 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val ≤ i.val) :
      g i=rr[i.val-(7+a.val+b.val+c.val+d.val+f.val+q.val+r.val)]'(by omega) := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_right (show p6.length ≤ i.val by omega)]
    congr 1
    omega
  have gRm (i : Fin 12) (h0 : 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val ≤ i.val) : g i∈R := by
    rw [gR i h0]
    exact (hrmem _).mp (List.getElem_mem _)
  have gU (i : Fin 12) (hi : 7 ≤ i.val) : g i∈U := by
    by_cases h0 : i.val < 7+a.val
    · exact hLU _ (gL0 i (by omega) h0)
    by_cases h1 : i.val < 7+a.val+b.val
    · exact hLU _ (gL1 i (by omega) h1)
    by_cases h2 : i.val < 7+a.val+b.val+c.val
    · exact hLU _ (gL2 i (by omega) h2)
    by_cases h3 : i.val < 7+a.val+b.val+c.val+d.val
    · exact hLU _ (gL3 i (by omega) h3)
    by_cases h4 : i.val < 7+a.val+b.val+c.val+d.val+f.val
    · exact hLU _ (gL4 i (by omega) h4)
    by_cases h5 : i.val < 7+a.val+b.val+c.val+d.val+f.val+q.val
    · exact hLU _ (gL5 i (by omega) h5)
    by_cases h6 : i.val < 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val
    · exact hLU _ (gL6 i (by omega) h6)
    exact (mem_sdiff.mp (gRm i (by omega))).1
  refine ⟨a,b,c,d,f,q,r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hel,g,?_⟩
  have symm : ∀ i j : Fin 12, edge e a b c d f q r i j=edge e a b c d f q r j i := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp only [edge,if_neg h,if_neg (Ne.symm h)]
      rw [min_comm j i,max_comm j i]
  suffices hh : ∀ i j : Fin 12, i < j → C.Adj (g i) (g j) → edge e a b c d f q r i j=true by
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
  by_cases hj : j.val < 7
  · rw [if_pos hj]
    have hi : i.val < 7 := by omega
    rw [g0 i hi,g0 j hj] at ha
    have hfi : Fin.ofNat 7 i.val = (⟨i.val,hi⟩ : Fin 7) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
    have hfj : Fin.ofNat 7 j.val = (⟨j.val,hj⟩ : Fin 7) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
    rw [hfi,hfj]
    exact (hc _ _).mpr ha
  rw [if_neg hj]
  by_cases hi : i.val < 7
  · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
    have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
    have f0 (k : Fin 7) (h : g j∈L k) (u : Fin 7) (hu : g j∈L u) : k=u := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis k u hne) h hu
    by_cases h0 : j.val < 7+a.val
    · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
      have eq0 := congrArg Fin.val he
      change i.val=0 at eq0
      simp [eq0,h0]
    by_cases h1 : j.val < 7+a.val+b.val
    · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
      have eq1 := congrArg Fin.val he
      change i.val=1 at eq1
      simp [eq1,h0,h1]
      omega
    by_cases h2 : j.val < 7+a.val+b.val+c.val
    · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
      have eq2 := congrArg Fin.val he
      change i.val=2 at eq2
      simp [eq2,h0,h1,h2]
      omega
    by_cases h3 : j.val < 7+a.val+b.val+c.val+d.val
    · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
      have eq3 := congrArg Fin.val he
      change i.val=3 at eq3
      simp [eq3,h0,h1,h2,h3]
      omega
    by_cases h4 : j.val < 7+a.val+b.val+c.val+d.val+f.val
    · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
      have eq4 := congrArg Fin.val he
      change i.val=4 at eq4
      simp [eq4,h0,h1,h2,h3,h4]
      omega
    by_cases h5 : j.val < 7+a.val+b.val+c.val+d.val+f.val+q.val
    · have he := f0 _ hLj 5 (gL5 j (by omega) h5)
      have eq5 := congrArg Fin.val he
      change i.val=5 at eq5
      simp [eq5,h0,h1,h2,h3,h4,h5]
      omega
    by_cases h6 : j.val < 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val
    · have he := f0 _ hLj 6 (gL6 j (by omega) h6)
      have eq6 := congrArg Fin.val he
      change i.val=6 at eq6
      simp [eq6,h0,h1,h2,h3,h4,h5,h6]
      omega
    · exact (hres _ (gRm j (by omega)) _ had).elim
  have hji : 7 ≤ j.val := by omega
  have hi3 : 7 ≤ i.val := by omega
  have hiR : 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val ≤ i.val := by
    by_contra hh
    by_cases h0 : i.val < 7+a.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i (by omega) h0))))))) _ (gU j hji) ha
    by_cases h1 : i.val < 7+a.val+b.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1))))))) _ (gU j hji) ha
    by_cases h2 : i.val < 7+a.val+b.val+c.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2)))))) _ (gU j hji) ha
    by_cases h3 : i.val < 7+a.val+b.val+c.val+d.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3))))) _ (gU j hji) ha
    by_cases h4 : i.val < 7+a.val+b.val+c.val+d.val+f.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL4 i (by omega) h4)))) _ (gU j hji) ha
    by_cases h5 : i.val < 7+a.val+b.val+c.val+d.val+f.val+q.val
    · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL5 i (by omega) h5))) _ (gU j hji) ha
    exact hleaf _ (mem_union_right _ (gL6 i (by omega) (by omega))) _ (gU j hji) ha
  have hjR : 7+a.val+b.val+c.val+d.val+f.val+q.val+r.val ≤ j.val := by omega
  have ha' := ha
  rw [gR i hiR,gR j hjR] at ha'
  have hpair := hord _ _ _ _ ha'
  simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,show i.val≠5 by omega,show i.val≠6 by omega,hiR,hjR,hpair]
end BSeven
open Finset SimpleGraph
open scoped Classical
namespace BSeven
open NineStarMatching
def rawCore (e : Fin 20) (m : Fin 64) (i j : Fin 7) : Bool :=
  let a := (min i j).val
  let b := (max i j).val
  if i=j then false
  else if b=6 then m.val.testBit a
  else SixForest.core e (Fin.ofNat 6 a) (Fin.ofNat 6 b)
def encode6 (p : Fin 6→Bool) : Fin 64 :=
  Fin.ofNat 64 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem encode6_spec (p : Fin 6→Bool) (i : Fin 6) :
    (encode6 p).val.testBit i.val=p i := by decide +revert
def coreReorder (e : Fin 20) (m : Fin 64) : Nat :=
  (![
    ![2739072,21909889,5133185,41059202,3036545,24282498,7509378,60036483,2774913,22185858,5412738,43259779,3319682,26486659,9742211,77637508,2742657,21924226,5151106,41163139,3058050,24390019,7645571,60860804,2800002,22296963,5552515,44087684,3488131,27343236,10828164,84228485,2739073,21891970,5118850,40901507,3025794,24128387,7383939,58764164,2767746,22035331,5290883,41991044,3226499,25246596,8731524,67451781,2739074,21777283,5032835,39897988,2968451,23153540,6638468,50678661,2739075,21089156,4574084,33934213,2739076,17419141,2739077,2739078],
    ![41082945,41065474,41061442,93151782,60097415,60101000,60097416,93151782,43352967,43356552,43352968,93151782,78218121,78221706,78218122,93151782,41288583,41292168,41288584,93151782,61473673,61477258,61473674,93151782,44958601,44962186,44958602,93151782,88998795,89002380,88998796,93151782,41059207,41062792,41059208,93151782,59409289,59412874,59409290,93151782,42894217,42897802,42894218,93151782,72254347,72257932,72254348,93151782,41059209,41062794,41059210,93151782,55739275,55742860,55739276,93151782,41059211,41062796,41059212,93151782,41059213,41062798,41059214,93151782],
    ![60232706,60075011,60235848,93151782,60231816,93119526,93266023,93151782,77937673,77937674,78451087,93151782,78422415,93119526,93266023,93151782,61164553,61164554,61936015,93151782,61907343,93119526,93266023,93151782,91267472,91267473,91296146,93151782,91267474,93119526,93266023,93151782,59071497,59071498,60101007,93151782,60072335,93119526,93266023,93151782,74752400,74752401,74781074,93151782,74752402,93119526,93266023,93151782,60072336,60072337,60101010,93151782,60072338,93119526,93266023,93151782,60072339,60072340,60101013,93151782,60072341,93119526,93266023,93151782],
    ![79209987,77937668,78242314,93151782,77980682,93119526,93266023,93151782,77948426,92857894,93007975,93151782,92745895,93119526,93266023,93151782,86625291,86625292,89005074,93151782,86912018,93119526,93266023,93151782,86653970,92857894,93007975,93151782,92745895,93119526,93266023,93151782,69852171,69852172,72260626,93151782,70167570,93119526,93266023,93151782,69909522,92857894,93007975,93151782,92745895,93119526,93266023,93151782,21912595,21912596,78221718,93151782,77963670,93119526,93266023,93151782,77934998,92857894,93007975,93151782,92745895,93119526,93266023,93151782],
    ![96811012,86625285,89022988,93151782,86926348,93119526,93266023,93151782,86664716,92857894,93007975,93151782,92745895,93119526,93266023,93151782,86632460,90761254,90914919,93151782,90652839,93119526,93266023,93151782,88555751,92857894,93007975,93151782,92745895,93119526,93266023,93151782,21912589,21912590,41065493,93151782,24292373,93119526,93266023,93151782,22199317,92857894,93007975,93151782,92745895,93119526,93266023,93151782,21941269,90761254,90914919,93151782,90652839,93119526,93266023,93151782,88555751,92857894,93007975,93151782,92745895,93119526,93266023,93151782],
    ![103401989,21912582,41083406,93151782,24306702,93119526,93266023,93151782,22210062,92857894,93007975,93151782,92745895,93119526,93266023,93151782,21948430,90761254,90914919,93151782,90652839,93119526,93266023,93151782,88555751,92857894,93007975,93151782,92745895,93119526,93266023,93151782,21916174,73984550,74141799,93151782,73879719,93119526,93266023,93151782,71782631,92857894,93007975,93151782,92745895,93119526,93266023,93151782,55005479,90761254,90914919,93151782,90652839,93119526,93266023,93151782,88555751,92857894,93007975,93151782,92745895,93119526,93266023,93151782],
    ![79172807,78582793,78317129,78241871,78055049,77979791,93086822,93086822,77796553,92857894,77685455,92857894,77653199,92857894,93086822,92857894,92317591,93102488,92812184,92898201,92550552,92636569,93086822,93086822,92317592,92857894,92346265,92857894,92317593,92857894,93086822,92857894,77637527,78422424,78132120,78218137,77870488,77956505,93086822,93086822,77637528,92857894,77666201,92857894,77637529,92857894,93086822,92857894,77637530,78422427,78132123,78218140,77870491,77956508,93086822,93086822,77637531,92857894,77666204,92857894,77637532,92857894,93086822,92857894],
    ![79245384,78586378,78327882,93151782,79270031,93266471,93086822,93151782,79233743,92857894,93007975,93151782,93946536,92857894,93086822,93151782,89022552,91298841,89230425,93151782,93131165,93266471,93086822,93151782,92898205,92857894,93007975,93151782,93946536,92857894,93086822,93151782,72278104,74783769,72715353,93151782,78451101,93266471,93086822,93151782,78218141,92857894,93007975,93151782,93946536,92857894,93086822,93151782,78218142,78451103,78218143,93151782,78451104,93266471,93086822,93151782,78218144,92857894,93007975,93151782,93946536,92857894,93086822,93151782],
    ![97391625,91427851,89768016,91316754,87670928,91284498,93086822,93086822,97558744,92857894,89337949,92857894,87240861,92857894,93086822,92857894,97296664,90761254,89079901,90761254,86982813,90761254,93086822,90761254,88555751,92857894,88555751,92857894,88555751,92857894,93086822,92857894,60075034,60075035,60103710,60103711,60075038,60075039,93086822,93086822,93102497,92857894,93131170,92857894,93102498,92857894,93086822,92857894,91267489,90761254,91296162,90761254,91267490,90761254,93086822,90761254,88555751,92857894,88555751,92857894,88555751,92857894,93086822,92857894],
    ![97395210,91431436,89768017,93151782,91427858,93266471,93086822,93151782,93918745,92857894,93007975,93151782,93946536,92857894,93086822,93151782,91822105,90761254,90914919,93151782,91882152,90761254,93086822,93151782,88555751,92857894,93007975,93151782,88555751,92857894,93086822,93151782,59433499,60103708,59433503,93151782,60075040,93266471,93086822,93151782,78453794,92857894,93007975,93151782,93946536,92857894,93086822,93151782,61938722,90761254,90914919,93151782,91882152,90761254,93086822,93151782,88555751,92857894,93007975,93151782,88555751,92857894,93086822,93151782],
    ![108172299,60232717,60121619,60121621,60089363,60089365,93086822,93086822,79210011,92857894,78242336,92857894,77980704,92857894,93086822,92857894,62433307,90761254,61497888,90761254,61236256,90761254,93086822,90761254,88555751,92857894,88555751,92857894,88555751,92857894,93086822,92857894,60336667,73984550,59433504,73984550,59171872,73984550,93086822,73984550,71782631,92857894,71782631,92857894,71782631,92857894,93086822,92857894,55005479,90761254,55005479,90761254,55005479,90761254,93086822,90761254,88555751,92857894,88555751,92857894,88555751,92857894,93086822,92857894],
    ![108175884,60236302,60121620,93151782,60232725,93266471,93086822,93151782,79238684,92857894,93007975,93151782,93946536,92857894,93086822,93151782,62461980,90761254,90914919,93151782,91882152,90761254,93086822,93151782,88555751,92857894,93007975,93151782,88555751,92857894,93086822,93151782,60365340,73984550,74141799,93151782,75137704,73984550,93086822,93151782,71782631,92857894,93007975,93151782,71782631,92857894,93086822,93151782,55005479,90761254,90914919,93151782,55005479,90761254,93086822,93151782,88555751,92857894,93007975,93151782,88555751,92857894,93086822,93151782],
    ![97394767,93954578,91889746,93262887,97387161,93119526,93086822,93119526,97558749,93951016,92825190,92825190,92484263,93119526,93086822,93119526,97264413,90761254,91882600,90761254,90652839,93119526,93086822,93119526,97526505,90761254,92825190,90761254,92484263,93119526,93086822,93119526,59433057,74113570,59433058,93262887,91292579,93119526,93086822,93119526,93131172,93951016,92825190,92825190,92484263,93119526,93086822,93119526,91292580,90761254,91882600,90761254,90652839,93119526,93086822,93119526,97526505,90761254,92825190,90761254,92484263,93119526,93086822,93119526],
    ![105795664,79245843,41570387,41082966,79270942,78586400,93086822,93086822,79238686,78328352,92825190,92825190,92484263,92484263,93086822,93086822,41584734,90761254,41369696,90761254,61497444,90761254,93086822,90761254,44982372,90761254,92825190,90761254,92484263,90761254,93086822,90761254,41552478,73984550,41111648,73984550,59433060,73984550,93086822,73984550,42917988,73984550,92825190,73984550,92484263,73984550,93086822,73984550,55005479,90761254,55005479,90761254,55005479,90761254,93086822,90761254,55005479,90761254,92825190,90761254,92484263,90761254,93086822,90761254],
    ![105795665,79245844,41570388,93151782,78586399,93266471,93086822,93151782,78328351,93008423,92825190,93151782,92484263,93266471,93086822,93151782,41369695,90761254,90914919,93151782,91882152,90761254,93086822,93151782,89785064,90761254,92825190,93151782,92484263,90761254,93086822,93151782,41111647,73984550,74141799,93151782,75137704,73984550,93086822,93151782,73040616,73984550,92825190,93151782,92484263,73984550,93086822,93151782,55005479,90761254,90914919,93151782,55005479,90761254,93086822,93151782,55005479,90761254,92825190,93151782,92484263,90761254,93086822,93151782],
    ![110469650,79274517,64135254,93262887,79270943,93119526,93086822,93119526,79238688,93951016,92825190,92825190,92484263,93119526,93086822,93119526,90915362,90761254,91882600,90761254,90652839,93119526,93086822,93119526,97526505,90761254,92825190,90761254,92484263,93119526,93086822,93119526,74142242,73984550,75138152,73984550,73879719,93119526,93086822,93119526,81011433,73984550,92825190,73984550,92484263,93119526,93086822,93119526,55005479,90761254,55005479,90761254,90652839,93119526,93086822,93119526,55005479,90761254,92825190,90761254,92484263,93119526,93086822,93119526],
    ![101005655,96811034,79772250,79245409,62966426,62439585,60314273,60228259,46189274,45662433,43537121,43451107,92563110,92563110,92563110,92563110,29440794,28913953,90728550,90728550,24663329,24577315,90728550,90728550,22566689,22480675,90728550,90728550,92563110,92563110,90728550,90728550,12925274,73984550,10040161,73984550,7914849,73984550,7542115,73984550,5818209,73984550,5445475,73984550,92563110,73984550,92563110,73984550,3750241,73984550,90728550,73984550,3090787,73984550,90728550,73984550,2832739,73984550,90728550,73984550,92563110,73984550,90728550,73984550],
    ![110440536,97595931,81080411,93151782,64127646,91886626,75138146,93151782,47350494,89789986,73041506,93151782,92563110,92563110,92563110,93151782,111489313,90915367,90728550,93151782,62439588,90915367,90728550,93151782,45662436,90915367,90728550,93151782,92563110,92563110,90728550,93151782,109130593,73984550,74141799,93151782,60314276,73984550,74141799,93151782,43537124,73984550,74141799,93151782,92563110,73984550,92563110,93151782,56263464,73984550,90728550,93151782,56263464,73984550,90728550,93151782,56263464,73984550,90728550,93151782,92563110,73984550,90728550,93151782],
    ![112071705,97391644,81109087,93151782,64360607,93119526,93266023,93151782,97130018,92746791,93954152,93151782,92563110,93119526,92563110,93151782,96839714,90915367,90728550,93151782,91885736,93119526,90728550,93151782,97551593,92746791,90728550,93151782,92563110,93119526,90728550,93151782,108008803,73984550,74141799,93151782,73879719,93119526,93266023,93151782,70943976,73984550,74141799,93151782,92563110,93119526,92563110,93151782,56263464,73984550,90728550,93151782,73879719,93119526,90728550,93151782,70943976,73984550,90728550,93151782,92563110,93119526,90728550,93151782],
    ![110440541,97624608,81080416,93890088,112070818,92743207,93086822,93086822,109740770,92857894,92484711,92857894,92563110,92857894,93086822,92857894,111517988,97560105,90728550,90728550,90391207,92743207,93086822,93086822,85595368,92857894,90728550,92857894,92563110,92857894,93086822,92857894,109130596,73984550,81015913,73984550,70944424,73984550,93086822,73984550,71782631,92857894,92484711,92857894,92563110,92857894,93086822,92857894,78218149,73984550,90728550,73984550,90391207,73984550,93086822,73984550,71782631,92857894,90728550,92857894,92563110,92857894,93086822,92857894]
  ] e) m
def perm (e : Fin 20) (m : Fin 64) (i : Fin 7) : Fin 7 :=
  Fin.ofNat 7 (coreReorder e m / 64 / 8^i.val % 8)
def kind (e : Fin 20) (m : Fin 64) : Nat := coreReorder e m % 64
def rawGood (e : Fin 20) (m : Fin 64) : Prop :=
  Function.Injective (perm e m) ∧
  (if kind e m<38 then
    ∀ i j : Fin 7, rawCore e m (perm e m i) (perm e m j)=core (Fin.ofNat 38 (kind e m)) i j
  else if kind e m=38 then
    rawCore e m (perm e m 0) (perm e m 1)=true ∧ rawCore e m (perm e m 0) (perm e m 2)=true ∧
    rawCore e m (perm e m 1) (perm e m 2)=true
  else if kind e m=39 then
    rawCore e m (perm e m 0) (perm e m 1)=true ∧ rawCore e m (perm e m 1) (perm e m 2)=true ∧
    rawCore e m (perm e m 2) (perm e m 3)=true ∧ rawCore e m (perm e m 3) (perm e m 0)=true
  else if kind e m=40 then
    ∀ i j : Fin 5, FiveCore.cyc i j=true →
      rawCore e m (perm e m (Fin.ofNat 7 i.val)) (perm e m (Fin.ofNat 7 j.val))=true
  else ∀ i j : Fin 6, SixCycle.cyc i j=true → rawCore e m (perm e m (Fin.castAdd 1 i)) (perm e m (Fin.castAdd 1 j))=true)
instance (e : Fin 20) (m : Fin 64) : Decidable (rawGood e m) := by unfold rawGood; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_base (e : Fin 20) (m : Fin 64) (i j : Fin 6) :
    rawCore e m (Fin.castAdd 1 i) (Fin.castAdd 1 j)=SixForest.core e i j := by
  fin_cases i <;> fin_cases j <;> rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_last (e : Fin 20) (m : Fin 64) (i : Fin 6) :
    rawCore e m (Fin.castAdd 1 i) 6=m.val.testBit i.val := by
  fin_cases i <;> rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_symm (e : Fin 20) (m : Fin 64) (i j : Fin 7) :
    rawCore e m i j=rawCore e m j i := by
  unfold rawCore
  rw [min_comm,max_comm]
  by_cases h:i=j <;> simp [h,Ne.symm]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 7 ↪ Fin 21) (e : Fin 20)
    (h : ∀ i j : Fin 6,SixForest.core e i j=true↔C.Adj (x (Fin.castAdd 1 i)) (x (Fin.castAdd 1 j))) :
    ∃ m : Fin 64,∀ i j : Fin 7,rawCore e m i j=true↔C.Adj (x i) (x j) := by
  classical
  let m := encode6 (fun i=>decide (C.Adj (x (Fin.castAdd 1 i)) (x 6)))
  refine ⟨m,?_⟩
  intro i j
  refine Fin.addCases (m:=6) (n:=1) (motive:=fun i=>rawCore e m i j=true↔C.Adj (x i) (x j)) ?_ ?_ i
  · intro a
    refine Fin.addCases (m:=6) (n:=1) (motive:=fun j=>rawCore e m (Fin.castAdd 1 a) j=true↔C.Adj (x (Fin.castAdd 1 a)) (x j)) ?_ ?_ j
    · intro b;rw [raw_base];exact h a b
    · intro b;have hb : Fin.natAdd 6 b=(6:Fin 7) := by fin_cases b;decide
      rw [hb,raw_last,encode6_spec,decide_eq_true_eq]
  · intro a
    have ha : Fin.natAdd 6 a=(6:Fin 7) := by fin_cases a;decide
    rw [ha]
    refine Fin.addCases (m:=6) (n:=1) (motive:=fun j=>rawCore e m 6 j=true↔C.Adj (x 6) (x j)) ?_ ?_ j
    · intro b;rw [raw_symm,raw_last,encode6_spec,decide_eq_true_eq,adj_comm]
    · intro b;have hb : Fin.natAdd 6 b=(6:Fin 7) := by fin_cases b;decide
      simp [hb,rawCore]
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck0 (m : Fin 64) : rawGood 0 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck1 (m : Fin 64) : rawGood 1 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck2 (m : Fin 64) : rawGood 2 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck3 (m : Fin 64) : rawGood 3 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck4 (m : Fin 64) : rawGood 4 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck5 (m : Fin 64) : rawGood 5 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck6 (m : Fin 64) : rawGood 6 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck7 (m : Fin 64) : rawGood 7 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck8 (m : Fin 64) : rawGood 8 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck9 (m : Fin 64) : rawGood 9 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck10 (m : Fin 64) : rawGood 10 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck11 (m : Fin 64) : rawGood 11 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck12 (m : Fin 64) : rawGood 12 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck13 (m : Fin 64) : rawGood 13 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck14 (m : Fin 64) : rawGood 14 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck15 (m : Fin 64) : rawGood 15 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck16 (m : Fin 64) : rawGood 16 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck17 (m : Fin 64) : rawGood 17 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck18 (m : Fin 64) : rawGood 18 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem rawCheck19 (m : Fin 64) : rawGood 19 m := by revert m; decide
end BSeven
namespace BSeven
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem checked_code (e : Fin 20) (m : Fin 64) : rawGood e m := by
  fin_cases e
  · exact rawCheck0 m
  · exact rawCheck1 m
  · exact rawCheck2 m
  · exact rawCheck3 m
  · exact rawCheck4 m
  · exact rawCheck5 m
  · exact rawCheck6 m
  · exact rawCheck7 m
  · exact rawCheck8 m
  · exact rawCheck9 m
  · exact rawCheck10 m
  · exact rawCheck11 m
  · exact rawCheck12 m
  · exact rawCheck13 m
  · exact rawCheck14 m
  · exact rawCheck15 m
  · exact rawCheck16 m
  · exact rawCheck17 m
  · exact rawCheck18 m
  · exact rawCheck19 m
end BSeven
open Finset SimpleGraph
open scoped Classical
namespace BSeven
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem choose_seven (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (h : (T.filter (branch C T)).card=7) :
    ∃ x : Fin 7 ↪ Fin 21,
      (∀ i,x i∈T ∧ branch C T (x i)) ∧
      ∀ w∈T,(∀ i,w≠x i)→¬branch C T w := by
  classical
  let B := T.filter (branch C T)
  let E : Fin 7 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe];exact h.symm)
  let x : Fin 7 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨x,?_,?_⟩
  · intro i;exact mem_filter.mp (E i).property
  · intro w hw hn hb
    let v : B := ⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
    exact hn (E.symm v) (congrArg Subtype.val (E.apply_symm_apply v).symm)

def extend6 (p : Fin 6→Fin 6) (hp : Function.Injective p) : Fin 7 ↪ Fin 7 := by
  let f : Fin 7→Fin 7 := Fin.addCases (m:=6) (n:=1) (motive:=fun _=>Fin 7) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 6 j)
  have hL (i : Fin 6) : f (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := Fin.addCases_left _
  have hR (i : Fin 1) : f (Fin.natAdd 6 i)=Fin.natAdd 6 i := Fin.addCases_right _
  refine ⟨f,?_⟩
  intro i j
  refine Fin.addCases (m:=6) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
  · intro a
    refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 a)=f j→Fin.castAdd 1 a=j) ?_ ?_ j
    · intro b h;rw [hL,hL] at h
      exact congrArg (Fin.castAdd 1) (hp (Fin.castAdd_injective 6 1 h))
    · intro b h;rw [hL,hR] at h
      have hh:=congrArg Fin.val h
      change (p a).val=6+b.val at hh
      omega
  · intro a
    refine Fin.addCases (motive:=fun j=>f (Fin.natAdd 6 a)=f j→Fin.natAdd 6 a=j) ?_ ?_ j
    · intro b h;rw [hR,hL] at h
      have hh:=congrArg Fin.val h
      change 6+a.val=(p b).val at hh
      omega
    · intro b h;rw [hR,hR] at h;exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem extend6_left (p : Fin 6→Fin 6) (hp : Function.Injective p) (i : Fin 6) :
    extend6 p hp (Fin.castAdd 1 i)=Fin.castAdd 1 (p i) := by
  change Fin.addCases (m:=6) (n:=1) (motive:=fun _=>Fin 7) (fun i=>Fin.castAdd 1 (p i)) (fun j=>Fin.natAdd 6 j) _=_
  exact Fin.addCases_left _

end BSeven
open Finset SimpleGraph
open scoped Classical
namespace BSeven
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem canonical_or_embeds (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (hnc:∀ x:Fin 6 ↪ Fin 21,(∀ i,x i∉S)→¬(∀ i,C.Adj (x i) (x (i+1))))
    (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=7) :
    TwoAttachment.target ⊑ Cᶜ ∨
    (let T := (univ : Finset (Fin 21))\S
    ∃ x : Fin 7 ↪ Fin 21,∃ e : Fin 38,
      (∀ i,x i∈T ∧ branch C T (x i)) ∧
      (∀ w∈T,(∀ i,w≠x i)→¬branch C T w) ∧
      ∀ i j,core e i j=true↔C.Adj (x i) (x j)) := by
  classical
  let T := (univ : Finset (Fin 21))\S
  obtain ⟨x,hx,hn⟩:=choose_seven C T h
  let x6 : Fin 6 ↪ Fin 21 := ⟨fun i=>x (Fin.castAdd 1 i),x.injective.comp (Fin.castAdd_injective 6 1)⟩
  rcases SixForest.six_selected C ht hα S hS hI hg x6 (fun i=>hx _) with h|⟨p,e,hp⟩
  · exact Or.inl h
  · let q := extend6 p p.injective
    let y := q.trans x
    have hy (i : Fin 7) : y i∈T ∧ branch C T (y i) := hx _
    have hyn (w : Fin 21) (hw:w∈T) (hnw:∀ i,w≠y i) : ¬branch C T w := by
      apply hn w hw
      intro j
      obtain ⟨i,hi⟩:=Finite.surjective_of_injective q.injective j
      exact fun he=>hnw i (by change w=x (q i);rw [hi];exact he)
    have hraw (i j : Fin 6) : SixForest.core e i j=true↔C.Adj (y (Fin.castAdd 1 i)) (y (Fin.castAdd 1 j)) := by
      change SixForest.core e i j=true↔C.Adj (x (q _)) (x (q _))
      rw [extend6_left,extend6_left]
      exact hp i j
    obtain ⟨m,hm⟩:=raw_exists C y e hraw
    have hgood := checked_code e m
    unfold rawGood at hgood
    obtain ⟨hr,hcert⟩:=hgood
    let w : Fin 7 ↪ Fin 21 := ⟨y ∘ perm e m,y.injective.comp hr⟩
    have hw (i : Fin 7) : w i∈T ∧ branch C T (w i) := hy _
    have hwn (i : Fin 7) : w i∉S := (mem_sdiff.mp (hw i).1).2
    split at hcert
    · right
      refine ⟨w,Fin.ofNat 38 (kind e m),hw,?_,?_⟩
      · intro v hv hnw
        apply hyn v hv
        intro j
        obtain ⟨i,hi⟩:=Finite.surjective_of_injective hr j
        exact fun he=>hnw i (by change v=y (perm e m i);rw [hi];exact he)
      · intro i j
        rw [←hcert i j]
        exact hm _ _
    · split at hcert
      · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (w 0))
          ((hm _ _).mp hcert.1) ((hm _ _).mp hcert.2.1)
          (w.injective.ne (by decide)) ((hm _ _).mp hcert.2.2)).elim
      · split at hcert
        · exact (FourBranchStructure.no_branch_square C ht hα S hS hI hg (w 0) (w 1) (w 2) (w 3)
            (hwn 0) (hwn 1) (hwn 2) (hwn 3) (w.injective.ne (by decide)) (w.injective.ne (by decide))
            (hw 0).2 (hw 1).2 (hw 2).2 (hw 3).2 ((hm _ _).mp hcert.1) ((hm _ _).mp hcert.2.1)
            ((hm _ _).mp hcert.2.2.1) ((hm _ _).mp hcert.2.2.2)).elim
        · split at hcert
          · let v : Fin 5 ↪ Fin 21 := ⟨fun i=>w (Fin.ofNat 7 i.val),by
                intro i j hh
                have he:=congrArg Fin.val (w.injective hh)
                apply Fin.ext
                simpa [Fin.ofNat,Nat.mod_eq_of_lt (show i.val<7 by omega),Nat.mod_eq_of_lt (show j.val<7 by omega)] using he⟩
            exact (FiveCore.no_branch_cycle5 C ht hα S hS hI hg v (fun i=>⟨hwn _,(hw _).2⟩)
              (fun i j h=>(hm _ _).mp (hcert i j h))).elim
          · let v : Fin 6 ↪ Fin 21 := ⟨fun i=>w (Fin.castAdd 1 i),w.injective.comp (Fin.castAdd_injective 6 1)⟩
            apply False.elim
            apply hnc v (fun i=>hwn _)
            intro i
            exact (hm _ _).mp (hcert i (i+1) (by fin_cases i <;> decide))
end BSeven
open Finset SimpleGraph
open scoped Classical
namespace BSeven
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem seven_branches (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C) (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hnc:∀ x:Fin 6 ↪ Fin 21,(∀ i,x i∉S)→¬(∀ i,C.Adj (x i) (x (i+1))))
    (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=7) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let T := (univ : Finset (Fin 21))\S
  have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  rcases canonical_or_embeds C ht hα S hS hI (hgate S hS hI) hnc hB with h|⟨x,e,hx,hn,hc⟩
  · exact h
  · obtain ⟨a,b,c,d,f,q,r,ha,hb,hd,hf,hz,hq,hr,hel,g,hs⟩:=indexed C T hT x hx hn e hc
    obtain ⟨n,hi,hm⟩:=complete e a b c d f q r hel
    exact SixCycle.lift_mask C g (edge e a b c d f q r) (fun i=>decode n i.val) hi hm hs
end BSeven
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro C ht hd ha he hdeg hgate hnc hmin hseven
  obtain ⟨S,hS,hI,hB⟩:=hseven
  have hall : NineStarMatching.allNoGate C := by
    intro S' hS' hi a b ha hb hab hg
    apply hgate S' a b hS' hi ha hb hab
    unfold TwoAttachment.graphGate TwoAttachment.gate at hg
    simpa only [decide_eq_false_iff_not] using hg
  have hEq : let T := (univ : Finset (Fin 21))\S
      T.filter (NineStarMatching.branch C T) = T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
    dsimp
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.branch_count_eq]
    ext v
    simp [NineStarMatching.branch]
  apply BSeven.seven_branches C ht ha hall S hS hI (hnc S hS hI)
  rw [hEq]
  exact hB
